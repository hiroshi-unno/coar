import uuid
import hashlib
from pathlib import Path
from datetime import datetime, timezone
from typing import Any
# from enum import StrEnum
import xml.etree.ElementTree as ET

YamlDict = dict[str, Any]
YamlList = list[Any]

def get_file_sha256(filepath: Path) -> str:
    """Calculates and returns the SHA-256 hash of a file."""
    sha256_hash = hashlib.sha256()
    with filepath.open("rb") as f:
        for byte_block in iter(lambda: f.read(4096), b""):
            sha256_hash.update(byte_block)
    return sha256_hash.hexdigest()

WitnessVersion = str
WitnessType = str

# class WitnessVersion(StrEnum):
#     V1 = '1.0'
#     V2 = '2.1'

# class WitnessType(StrEnum):
#     Correctness = 'correctness'
#     Violation = 'violation'

def write_graphml(graphml: ET.ElementTree, output_filepath: Path):
    ET.indent(graphml, space='    ')
    graphml.write(
        output_filepath,
        encoding='utf-8',
        xml_declaration=True
    )

def print_graphml(graphml: ET.ElementTree):
    ET.indent(graphml, space='    ')
    ET.dump(graphml)

class WitnessV1:
    def __init__(
            self,
            verifier_name: str,
            verifier_version: str,
            input_file_path: Path,
            specification: Path
        ):
        self.verifier_name = verifier_name
        self.verifier_version = verifier_version
        self.input_file_path = input_file_path
        self.specification = specification

    def gen_witness(self, witness_type: WitnessType) -> ET.ElementTree:
        root = ET.Element(
            'graphml',
            attrib={
                "xmlns": "http://graphml.graphdrawing.org/xmlns",
                "xmlns:xsi": "http://www.w3.org/2001/XMLSchema-instance",
            }
        )
        graph = ET.SubElement(root, 'graph', edgedefault='directed')

        metadata_elems = self.gen_metadata()
        for key, value in metadata_elems.items():
            new_data = ET.SubElement(graph, 'data', key=key)
            new_data.text = value
            
            _new_key = ET.SubElement(
                root,
                'key',
                attrib={
                    "attr.name": key,
                    "attr.type": "string",
                    "for": "graph",
                    "id": key
                }
            )

        return ET.ElementTree(root)

    def gen_metadata(self) -> dict[str, str]:
        """Generates metadata (UUID, timestamp, etc...)."""
        
        creation_time = datetime.now(timezone.utc).isoformat(timespec='seconds')
        witness_type_str = 'violation_witness'

        metadata = {
            # 'witness-format-version': "1.0",
            'witness-type': witness_type_str,
            'creationtime': creation_time,
            'producer': f"{self.verifier_name} {self.verifier_version}"
        }
        metadata |= self.gen_task()

        return metadata

    def gen_task(self) -> dict[str, str]:
        """Generates task from a file list."""

        input_file_hash = get_file_sha256(self.input_file_path)
        input_file_strs = str(self.input_file_path)

        return {
            'programfile': input_file_strs,
            'programhash': input_file_hash,
            'specification': self.specification.read_text(),
            'architecture': '32bit',
            'sourcecodelang': 'C',
        }


class WitnessV2:
    def __init__(
            self,
            verifier_name: str,
            verifier_version: str,
            input_file_paths: list[Path],
            specification: Path
        ):
        self.verifier_name = verifier_name
        self.verifier_version = verifier_version
        self.input_file_paths = input_file_paths
        self.specification = specification

    def gen_witness(self, witness_type: WitnessType):
        metadata = self.gen_metadata()

        entry_type = 'invariant_set'
        content = self.gen_invariant_set()
        
        return {
            'entry_type': entry_type,
            'metadata': metadata,
            'content': content,
        }

    def gen_metadata(self) -> YamlDict:
        """Generates metadata (UUID, timestamp, etc...)."""
        
        entry_uuid = str(uuid.uuid4())
        creation_time = datetime.now(timezone.utc).isoformat().replace('+00:00', 'Z')

        return {
            'format_version': "2.1",
            'uuid': entry_uuid,
            'creation_time': creation_time,
            'producer': {
                'name': self.verifier_name,
                'version': self.verifier_version,
            },
            'task': self.gen_task(),
        }

    def gen_invariant_set(self) -> YamlList:
        return []

    def gen_task(self) -> YamlDict:
        """Generates task from a file list."""

        input_file_hashes = {fpath.name: get_file_sha256(fpath) for fpath in self.input_file_paths}
        input_file_strs = list(input_file_hashes.keys())

        return {
            'input_files': input_file_strs,
            'input_file_hashes': input_file_hashes,
            'specification': self.specification.read_text(),
            'data_model': 'ILP32',
            'language': 'C',
        }
