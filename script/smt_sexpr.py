"""Small SMT S-expression reader for offline analyzers and certificate replay.

Keep quoted symbols and SMT strings opaque, including doubled string quotes.
This checks token closure and parentheses, not SMT typing or command legality.
"""
import re


_TOKEN = re.compile(r'\s+|;[^\n]*|[()]|\|[^|]*\||"(?:[^"]|"")*"|[^\s();|"]+')
_LITERAL = re.compile(r'(?:0|[1-9][0-9]*)(?:\.[0-9]+)?\Z|#b[01]+\Z|#x[0-9a-fA-F]+\Z')


def identifier_key(name):
    """Key for a declared identifier or an already decoded identifier name.

    The caller supplies identifier context; a decoded name such as 0 is still
    a name here. Use symbol_key instead for tokens occurring inside terms.
    """
    return name[1:-1] if name.startswith('|') and name.endswith('|') else name


def symbol_key(token):
    """Identifier key for term rewriting; lexical constants have no key.

    Quoted numeral/string-like names are identifiers. Core true/false remain
    symbols, so a local binder can shadow them in the native solver dialect.
    This does not resolve sorts, qualified identifiers or overloaded operators.
    """
    if token.startswith('|') and token.endswith('|'):
        return identifier_key(token)
    if token.startswith('"') or _LITERAL.fullmatch(token):
        return None
    return token


def term_identifier_key(identifier):
    """Name of a simple/qualified term identifier, excluding lexical literals.

    An `as` annotation has identifier context followed by opaque sort metadata.
    Indexed identifiers and arbitrary compound heads have no key here. This
    is syntactic lookup, not validation of the annotation or overload resolution.
    """
    if isinstance(identifier, str):
        return symbol_key(identifier)
    if (isinstance(identifier, list) and len(identifier) == 3
            and identifier[0] == 'as' and isinstance(identifier[1], str)):
        return symbol_key(identifier[1])
    return None


def tokenize(text):
    tokens = []
    offset = 0
    while offset < len(text):
        match = _TOKEN.match(text, offset)
        if match is None:
            raise ValueError(f'unterminated quoted token at offset {offset}')
        token = match.group()
        if not token.isspace() and not token.startswith(';'):
            tokens.append(token)
        offset = match.end()
    return tokens


def parse_tokens(tokens):
    output = []
    stack = [output]
    for token in tokens:
        if token == '(':
            child = []
            stack[-1].append(child)
            stack.append(child)
        elif token == ')':
            if len(stack) == 1:
                raise ValueError('unbalanced input: unexpected closing parenthesis')
            stack.pop()
        else:
            stack[-1].append(token)
    if len(stack) != 1:
        raise ValueError('unbalanced input: missing closing parenthesis')
    return output
