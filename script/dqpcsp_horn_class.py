#!/usr/bin/env python3
# Classifies every assert of benchmarks/DQpCSP/*/*.smt2 by Horn shape, after
# inlining define-fun abbreviations:
#   horn     -- at most one positive predicate literal, universal predicates included (QCHC/DQCHC)
#   ext-only -- at most one positive existential literal, universal literals free (QECHC/DQECHC)
#   non-ext  -- neither (e.g. a Boolean equality between unknown atoms)
# and counts the clauses with a first-order quantifier inside the body or head ("inner"); among
# those, "unknown-under-quantifier" counts clauses with an *unknown* predicate inside such a
# quantifier -- an existentially quantified Horn clause (head) or a universally quantified CHC
# (body), both outside the Horn classes above.  Quantified constraints
# over universal predicates only are inside the class.
# Polarity: a literal is positive when it would be positive in the clause's CNF; nested
# implications are handled; a predicate atom below a theory symbol (=, ite, ...) counts with
# both polarities.  Run from the repository root: python3 script/dqpcsp_horn_class.py [FILE...]
# (no FILE: every benchmarks/DQpCSP/*/*.smt2; a FILE elsewhere is printed by its whole path)
import glob
import sys
from smt_sexpr import tokenize, parse_tokens as parse, symbol_key, term_identifier_key

def _rewrite_qualified_identifier(node, rewrite):
    """Rewrite a simple term identifier; keep `as` and its sort annotation opaque.

    Replacements are assumed to have the source identifier's sort. A compound
    term or literal replaces the complete qualified occurrence, since `as`
    takes an identifier, not an arbitrary term. Indexed identifiers are left
    intact; this helper does not resolve overloaded declarations or SMT types.
    """
    identifier = node[1]
    if not isinstance(identifier, str):
        return node
    replacement = rewrite(identifier)
    if not isinstance(replacement, str) or symbol_key(replacement) is None:
        return replacement
    return ['as', replacement, node[2]]


def _rewrite_annotation(node, rewrite):
    """Rewrite the body and known trigger terms; preserve other attribute values.

    Attribute values are optional non-keyword S-expressions, not arbitrary
    logical operands. :pattern contains a sequence of terms; Z3's :no-pattern
    contains one term. Both use the body's binding environment. This is not
    general annotation validation or interpretation of custom attributes.
    """
    result = ['!', rewrite(node[1])]
    index = 2
    while index < len(node):
        key = node[index]
        result.append(key)
        index += 1
        if index == len(node) or (isinstance(node[index], str)
                                 and node[index].startswith(':')):
            continue
        value = node[index]
        if key == ':pattern' and isinstance(value, list):
            value = [rewrite(term) for term in value]
        elif key == ':no-pattern':
            value = rewrite(value)
        result.append(value)
        index += 1
    return result


def subst(e,m):
    """Simultaneous, capture-avoiding substitution for quantifiers, lambda and parallel let.

    This operates on the small analyzer AST, not the production SMT parser.
    Binder sorts, qualified sort annotations and non-term attributes are opaque.
    Known trigger terms are rewritten in the body's binding environment.
    """
    name = symbol_key
    def atoms(node):
        if isinstance(node,str): return {name(node)} if name(node) is not None else set()
        return set().union(*(atoms(x) for x in node)) if node else set()
    mapping={name(k):v for k,v in m.items()}
    used=atoms(e)|set(mapping)
    for value in mapping.values(): used.update(atoms(value))
    def walk(node,env):
        if isinstance(node,str): return env.get(name(node),node) if name(node) is not None else node
        if not node: return []
        if node[0]=='match':
            raise ValueError('unsupported match binder in syntax analysis')
        if node[0] == '!' and len(node) >= 3:
            return _rewrite_annotation(node, lambda term: walk(term, env))
        if len(node) == 3 and node[0] == 'as':
            return _rewrite_qualified_identifier(node, lambda identifier: walk(identifier, env))
        if node[0] in ('forall','exists','lambda','let'):
            bindings=node[1]
            active={k:v for k,v in env.items() if k not in {name(p[0]) for p in bindings}}
            incoming=set().union(*(atoms(v) for v in active.values())) if active else set()
            renames={}
            for variable,_ in bindings:
                if name(variable) in incoming:
                    index=0
                    while f'__dq_bound_{index}' in used: index+=1
                    fresh=f'__dq_bound_{index}'
                    used.add(fresh)
                    renames[name(variable)]=fresh
            # let RHSs see the outer environment: SMT-LIB let is parallel.
            declarations=[[renames.get(name(v),v), walk(value,env) if node[0]=='let' else value]
                          for v,value in bindings]
            body=walk(node[2],renames) if renames else node[2]
            return [node[0],declarations,walk(body,active)]
        return [walk(x,env) for x in node]
    return walk(e,mapping)
def inline_macros(expression, definitions):
    """Expand acyclic macros of any result sort in definition scope."""
    name = symbol_key
    def atoms(node):
        if isinstance(node,str): return {name(node)} if name(node) is not None else set()
        return set().union(*(atoms(x) for x in node)) if node else set()
    defs={name(k):v for k,v in definitions.items()}
    used=atoms(expression)|set(defs)
    for params,body in defs.values(): used.update(map(name,params)); used.update(atoms(body))
    def fresh():
        index=0
        while f'__dq_local_{index}' in used: index+=1
        result=f'__dq_local_{index}'; used.add(result); return result
    def expand(symbol,args,stack):
        params,body=defs[symbol]
        if len(args)!=len(params): raise ValueError('macro arity mismatch: '+symbol)
        if symbol in stack: raise ValueError('recursive macro: '+symbol)
        # Actual arguments were expanded in caller scope. The remaining names in
        # the body belong to the definition scope, never the caller's locals.
        return walk(body,dict(zip(map(name,params),args)),stack|{symbol})
    def walk(node,local,stack):
        if isinstance(node,str):
            symbol=name(node)
            if symbol is None: return node
            if symbol in local: return local[symbol]
            if symbol in defs and not defs[symbol][0]: return expand(symbol,[],stack)
            return node
        if not node: return []
        if node[0]=='match':
            raise ValueError('unsupported match binder in syntax analysis')
        head=node[0]
        if head == '!' and len(node) >= 3:
            return _rewrite_annotation(node, lambda term: walk(term, local, stack))
        if len(node) == 3 and head == 'as':
            return _rewrite_qualified_identifier(node,
                                                 lambda identifier: walk(identifier, local, stack))
        if head in ('forall','exists','lambda'):
            renamed={name(v):fresh() for v,_ in node[1]}
            return [head,[[renamed[name(v)],sort] for v,sort in node[1]],
                    walk(node[2],dict(local,**renamed),stack)]
        if head=='let':
            values={name(v):walk(value,local,stack) for v,value in node[1]}
            return walk(node[2],dict(local,**values),stack)
        head_name=term_identifier_key(head)
        if head_name not in local and head_name in defs:
            return expand(head_name,[walk(x,local,stack) for x in node[1:]],stack)
        return [walk(x,local,stack) for x in node]
    return walk(expression,{},frozenset())

def _check_analysis_commands(top):
    """Refuse command semantics outside static nonrecursive term analysis."""
    for command in top:
        if (isinstance(command,list) and command
                and command[0] in ('push','pop','reset','reset-assertions')):
            raise ValueError('unsupported scope command: '+command[0])
        if (isinstance(command,list) and command
                and command[0] in ('rule','query')):
            raise ValueError('unsupported rule/query command: '+command[0])
        if (isinstance(command,list) and command
                and command[0] in ('define-fun-rec','define-funs-rec')):
            raise ValueError('unsupported recursive definition: '+command[0])

def report(path):
    with open(path) as stream:
        top=parse(tokenize(stream.read()))
    _check_analysis_commands(top)
    uni=set();exi=set();defs={}
    for c in top:
        if not isinstance(c,list) or not c: continue
        h=c[0]
        if h=='declare-forall-fun' and c[3] in ('Bool','|Bool|'): uni.add(symbol_key(c[1]))
        elif h in ('declare-fun','declare-const') and c[-1] in ('Bool','|Bool|'): exi.add(symbol_key(c[1]))
        elif h in ('declare-dep-exists-fun','declare-rel'): exi.add(symbol_key(c[1]))
        elif h=='define-fun': defs[c[1]]=([p[0] for p in c[2]],c[4])
        elif h=='define-const': defs[c[1]]=([],c[3])
    syms=uni|exi
    def inline(e): return inline_macros(e,defs)
    def is_atom(e): return isinstance(e,list) and e and term_identifier_key(e[0]) in syms
    flags=set()
    def lits(e,pol,acc,depth,bound=frozenset()):
        if isinstance(e,str):
            symbol=symbol_key(e)
            if symbol in syms and symbol not in bound: acc.append((pol,symbol))
            return
        if not e: return
        h=e[0]
        operator=term_identifier_key(h)
        if h=='!' and len(e)>=3:
            # Term attributes are metadata; the body keeps its clause polarity.
            lits(e[1],pol,acc,depth,bound); return
        if h=='as' and len(e)==3:
            # Qualification does not make its sort a Boolean term operand.
            lits(e[1],pol,acc,depth,bound)
            return
        if is_atom(e) and operator not in bound:
            acc.append((pol,operator))
            # Predicates inside arguments are occurrences too; their Boolean
            # effect is not the polarity of the enclosing predicate application.
            for x in e[1:]:
                sub=[]; lits(x,True,sub,depth,bound)
                if sub:
                    flags.add('atom-in-argument')
                    acc.extend([(True,s) for _,s in sub]+[(False,s) for _,s in sub])
            return
        if operator=='not': lits(e[1],not pol,acc,depth,bound); return
        if operator=='=>':
            for x in e[1:-1]: lits(x,not pol,acc,depth,bound)
            lits(e[-1],pol,acc,depth,bound); return
        if h=='lambda':
            # The declaration list contains sorts, not term operands. Lambda
            # binds array indices but adds no logical quantifier depth. Keep
            # the existing conservative treatment of its Boolean body.
            sub=[]; lits(e[2],True,sub,depth,bound|{symbol_key(p[0]) for p in e[1]})
            if sub:
                flags.add('atom-under-lambda')
                acc.extend([(True,s) for _,s in sub]+[(False,s) for _,s in sub])
            return
        if h in ('forall','exists'):
            if depth>0: flags.add('inner-'+h+('-pos' if pol else '-neg'))
            sub=[]; lits(e[2],pol,sub,depth+1,bound|{symbol_key(p[0]) for p in e[1]})
            # Only an outer effective universal quantifier may contain unknowns.
            # Positive exists and negative forall require a witness choice;
            # dropping that distinction invalidates the least-solution theorem.
            if (depth>0 or (h=='exists')==pol) and any(x in exi for _,x in sub):
                flags.add('UNKNOWN-UNDER-QUANTIFIER')
            acc.extend(sub); return
        if h=='let':
            lits(subst(e[2],dict(e[1])),pol,acc,depth,bound); return
        if operator in ('and','or'):
            for x in e[1:]: lits(x,pol,acc,depth,bound)
            return
        for x in e[1:]:
            # Nullary predicates are bare symbols, not just list applications.
            sub=[]; lits(x,True,sub,depth,bound)
            if sub:
                flags.add('atom-under-'+(h if isinstance(h,str) else 'app'))
                acc.extend([(True,s) for _,s in sub]+[(False,s) for _,s in sub])
    n=horn=ext=other=inner=outside=0
    all_flags=set()
    for c in top:
        if isinstance(c,list) and c and c[0]=='assert':
            n+=1; flags.clear(); acc=[]; lits(inline(c[1]),True,acc,0)
            if any(f.startswith('inner-') for f in flags): inner+=1
            if 'UNKNOWN-UNDER-QUANTIFIER' in flags: outside+=1
            all_flags.update(flags)
            pos=[p for pl,p in acc if pl]; posE=[p for p in pos if p in exi]
            if len(pos)<=1: horn+=1
            elif len(posE)<=1: ext+=1
            else: other+=1
    name=path.split('benchmarks/DQpCSP/')[1] if 'benchmarks/DQpCSP/' in path else path
    print(f"{name:44s} asserts={n:3d} horn={horn:3d} ext-only={ext:2d} non-ext={other:2d} inner-quantifier={inner:2d} unknown-under-quantifier={outside:2d} flags={sorted(f for f in all_flags if f!='UNKNOWN-UNDER-QUANTIFIER')}")
if __name__=='__main__':
    for f in sys.argv[1:] or sorted(glob.glob('benchmarks/DQpCSP/*/*.smt2')): report(f)
