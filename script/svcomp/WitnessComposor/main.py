#! /usr/bin/python3
import argparse
from pathlib import Path
import yaml

from gen_metadata import *

def parse_arguments() -> argparse.Namespace:
    """Parses and returns command-line arguments."""
    parser = argparse.ArgumentParser(
        description="Generate witness refering given input files."
    )
    
    parser.add_argument(
        'property_file',
        metavar='PRP_FILE',
        type=Path,
        help='property(.prp) file which contains the specification considered by verifier'
    )
    parser.add_argument(
        'input_files',
        metavar='C_FILE',
        nargs='+',
        type=Path,
        help='One or more input C(.c) files to process'
    )
    parser.add_argument(
        '--verifier-name',
        metavar='NAME',
        default='muval',
        type=str,
        help='The name of verifier which used for the task(default: \'muval\').'
    )
    parser.add_argument(
        '--verifier-version',
        metavar='VERSION',
        type=str,
        required=True,
        help='The version of verifier which used for the task.'
    )
    parser.add_argument(
        '--witness-version',
        type=WitnessVersion,
        # choices=list(WitnessVersion),
        required=True,
        help='The version of witness.'
    )
    parser.add_argument(
        '--witness-type',
        type=WitnessType,
        # choices=list(WitnessType),
        required=True,
        help='The type of witness.'
    )
    parser.add_argument(
        '-o', '--output',
        type=Path,
        default=None,
        help='The path which result yaml data written'
    )

    return parser.parse_args()

def write_yaml(data: YamlDict, output_filepath: Path):
    """Writes dictionary data to a YAML file."""
    # print(f"Writing output to '{output_filepath}'...")
    with output_filepath.open('w', encoding='utf-8') as f:
        yaml.dump([data, ], f, allow_unicode=True, sort_keys=False)

def main():
    """Main orchestration function."""
    args = parse_arguments()

    match args.witness_version:
        case '1.0':
            witness_v1 = WitnessV1(
                args.verifier_name,
                args.verifier_version,
                args.input_files[0],
                args.property_file
            )

            witness_graphml = witness_v1.gen_witness(args.witness_type)
            # print("--- Output graphml ---")
            # print_graphml(witness_graphml)

            if args.output is not None:
                output_filepath = args.output
                write_graphml(witness_graphml, output_filepath)
    
                # print(f"\nSuccessfully created '{output_filepath}'")

        
        case '2.1':
            witness_v2 = WitnessV2(
                args.verifier_name,
                args.verifier_version,
                args.input_files,
                args.property_file
            )

            witness_yamldict = witness_v2.gen_witness(args.witness_type)
            # print("--- Output YAML ---")
            # print(yaml.dump(witness_yamldict, allow_unicode=True, sort_keys=False))

            if args.output is not None:
                output_filepath = args.output
                write_yaml(witness_yamldict, output_filepath)
    
                # print(f"\nSuccessfully created '{output_filepath}'")


if __name__ == "__main__":
    main()