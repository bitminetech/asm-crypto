#!/usr/bin/env python3
"""Decode an externally selected equal proof manifest."""
import argparse
import base64
import bz2
import gzip
import hashlib
import json
import lzma
import os
from pathlib import Path
import struct
import sys
import zlib

PACKED_SOURCES = b"ASM-EQUAL-SOURCES1\n"
REFERENCED_SOURCES = b"ASM-EQUAL-SOURCE-TABLE1\n"
INDEXED_SOURCES = b"ASM-EQUAL-SOURCE-TABLE2\n"
DIGESTED_SOURCES = b"ASM-EQUAL-SOURCE-DIGEST1\n"
SOURCE_HASH_LENGTH = 32

# Version 1 uses a fixed public compression dictionary. Each variable still
# carries the complete wire manifest and is independently decodable.
DICTIONARY_V1 = (
    b'ASM-EQUAL-COMPACT1\n{"expected_statement":"import Proofs.'
    b'\\n\\nopen Crypto.Baseline\\nexample : Stateless.Equal requirements := '
    b'Crypto.ARM64.equal\\n","source_closure_sha256":""}\n'
)


# Add recurring Lean syntax and manifest keys. The dictionary is fixed and
# contains no per-revision input. Keep v1 decoding for already published pins.
DICTIONARY_V2 = DICTIONARY_V1 + (
    b'ASM-EQUAL-SOURCE-DIGEST1\n{"expected_statement_sha256":"","proof_id":"equal",'
    b'"expected_statement":"import Proofs.\\nopen Crypto.Baseline\\nnamespace Crypto.'
    b'\\nopen EthLib.Cryptography.Bls (Fp12)\\nopen Crypto.BlsFp12Mul (fromFp12 toFp12 element values)'
    b'\\n\\nnamespace ARM64.Ambient\\nopen Crypto.ARM64.Imported\\n'
    b'\\nnamespace X86_64.ADX.Ambient\\nopen X86 Crypto.X86_64 (Event byteView savedReg platformState)'
    b'\\nnamespace RISCV64.Ambient\\nopen Crypto.RISCV64.SailPort\\n'
    b'\\nexample {base : BitVec 64} (c : Invocation base) (env : Environment c)'
    b' (events : List InstructionObservation) (out : Arm64.State)'
    b' (path : specification.scheduled c env events out) :\\n    '
    b' (t : CPU) (r : specification.result c t) :\\n    t.reg 10 = 0 '
    b' (c.cpu.readReg64 .x0) (c.cpu.regs.get .rdi) (c.cpu.reg 10) '
    b' (byteView t.mem) (byteView c.cpu.mem) specification.stepBound c = instructionBound '
    b' (scope base c.cpu).exclusive p serialOut.mem.cells p = c.cpu.mem.cells p '
    b'\\n  path\\n\\nend RISCV64.Ambient\\n'
    b'\\nexample : Stateless.Equal bls_fp12_.requirements :=\\n  Crypto.'
    b'BlsFp12.ARM64.Ambient.bls_fp12_.equal\\n'
    b'BlsFp12.X86_64.Ambient.bls_fp12_.equal\\n'
    b'BlsFp12.RISCV64.Ambient.bls_fp12_.equal\\n'
    b'\\n","source_closure_sha256":""}\n'
)


# The z3 dictionary extends v2 with JSON-escaped lines common to the Lean
# statements for multiple functions. Freeze these bytes for existing pins.
# Use a new prefix for future dictionaries so each version remains decodable.
DICTIONARY_V3 = DICTIONARY_V2 + (
    '    (events : List (List Access)) (out : CPU) (path : specification.scheduled c env events out) :\\n'
    '    (run : specification.costed c env profile events out cost) :\\n'
    '    (∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p →\\n'
    '    ModeledCPUABI c.cpu out ∧\\n'
    '    OpSchedule polyInstruction Op.width Op.step Op.accesses env.legacy.schedule 0 env.machine\\n'
    '    out.readReg64 .x0 = 0#64 ∧ out.pc = c.cpu.readReg64 .lr ∧ out.sp = c.cpu.sp ∧\\n'
    'example {base : BitVec 64} (c : Invocation base) (env : Environment c)\\n'
    'example {base : BitVec 64} (c : Invocation base) (t : Arm64.State) (r : specification.result c t) :\\n'
    'example {base : BitVec 64} (c : Invocation base) :\\n'
    'example {base} (c : Caller base) :\\n'
    'open Crypto.P256.ModAdd.X86_64 (readLimbs)\\n'
    'open EthLib.Base.ByteOrder (ofLE toLE)\\n'
    '    Crypto.X86_64.platformState out = Crypto.X86_64.platformState c.cpu ∧\\n'
    '    ScheduledPath c.cpu c.authority env 0 c.cpu events out ∧\\n'
    '    out.pc = c.cpu.reg 1#5 ∧ out.reg 2#5 = c.cpu.reg 2#5 ∧\\n'
    '    out.readReg64 .x0 = 0 ∧ out.pc = c.cpu.readReg64 .lr ∧ out.status = .Running ∧\\n'
    '  referenceWithFPCR c env fpcr\\n'
    'example {base} (c : Call base) :\\n'
    'example {base} (c : Invocation base) (env : c.Environment)\\n'
    'open Crypto.RISCV64.SailPort (Machine StateAgrees SystemRegistersAgree)\\n'
    'open EthLib.Base.ByteOrder (toLE)\\n'
    'open EthLib.Cryptography.Bls (Fr)\\n'
    '      StateAgrees final out ∧ SystemRegistersAgree env.machine final) ∧\\n'
    '    Crypto.ARM64.Linked.LinkedSchedule (imageAt base) env 0 c.cpu events out ∧\\n'
    '    t.pc = c.cpu.readReg64 .lr ∧ ModeledCPUABI c.cpu t ∧ t.status = .Running :=\\n'
    '    t.readReg64 .x0 = 0 ∧\\n'
    '    t.reg 3 = c.cpu.reg 3 ∧ t.reg 4 = c.cpu.reg 4 :=\\n'
    '    ∃ serialOut, Crypto.ARM64.Linked.LinkedExecution (imageAt base) c.cpu events serialOut ∧\\n'
    'end ARM64.Ambient\\n'
    'end RISCV64.Ambient\\n'
    'example {base} (c : Invocation base) (env : c.Environment) (fpcr : BitVec 32) :\\n'
    'example {base} (c : Invocation base) (out : Arm64.State) (r : specification.result c out) :\\n'
    'namespace ARM64.Ambient\\n'
    'namespace RISCV64.Ambient\\n'
    'open Crypto.P256.ModAdd.ARM64 (readLimbs)\\n'
    '      StateAgrees machine out ∧ SystemRegistersAgree env.machine machine) ∧\\n'
    '      ⟨c.cpu, fpcr⟩ events ⟨out, fpcr⟩) ∧\\n'
    '    (events : List Event) (out : Cpu) (path : specification.scheduled c env events out) :\\n'
    '    (path : specification.scheduled c env events out) :\\n'
    '    (∀ fpcr, FramedSchedule base env framedStep (framedAmbient env) 0\\n'
    '    (∀ i : Fin 6, t.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)) ∧\\n'
    '    out.regs.get .rax = 0#64 ∧\\n'
    '    t.ms = none ∧ platformState t = platformState c.cpu :=\\n'
    '    t.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧\\n'
    '    t.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧\\n'
    'end X86_64.Ambient\\n'
    'example {base : BitVec 64} (c : Call base) (env : c.Environment)\\n'
    'example {base : BitVec 64} (c : Call base) (t : CPU) (r : specification.result c t) :\\n'
    'example {base : Val} (c : Call base) (t : Cpu) (r : specification.result c t) :\\n'
    'example {base : Val} (c : Call base) :\\n'
    'example {base} (c : Invocation base) (out : Cpu) (r : specification.result c out) :\\n'
    'namespace X86_64.Ambient\\n'
    'open Crypto.X86_64 (Event byteView savedReg platformState)\\n'
    'example {base : BitVec 64} (c : Call base) :\\n'
    'example {base : Val} (c : Call base) (env : c.Environment)\\n'
    '    out.regs.get .rax = 0 ∧ out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧\\n'
    '    (events : List InstructionObservation) (out : Arm64.State)\\n'
    '    out.regs.get .rax = 0#64 ∧ out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧\\n'
    'open Crypto.Keccak256 (byteLength)\\n'
    'open Crypto.P256.ModAdd.RISCV64 (readLimbs)\\n'
    'variable [FeatureProfile]\\n'
    '      out.mem.cells p = c.cpu.mem.cells p) :=\\n'
    '    out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧\\n'
    'open Crypto.HMACSHA256.RISCV64 (frameSlot)\\n'
    'set_option maxRecDepth 24000\\n'
    '      out.mem.read p = c.cpu.mem.read p) :=\\n'
    '    platformState out = platformState c.cpu ∧\\n'
    'open Crypto.BlsFp2MulNrStandard.ARM64 (framedStep framedAmbient)\\n'
    '    out.regs.get .rsp = c.cpu.regs.get .rsp + 8 ∧ out.ms = none ∧\\n'
    'open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)\\n'
    '    (∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)) ∧\\n'
    '    out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧\\n'
    'open EthLib.Base.ByteOrder (ofLE)\\n'
    'open Crypto.RISCV64 (CPU)\\n'
    'example {base} (c : Invocation base) :\\n'
    '    (run : specification.scheduled c env trace out) :\\n'
    'open Crypto.RISCV64 (CPU Access)\\n'
    'namespace X86_64\\n'
    'namespace ARM64\\n'
    'namespace RISCV64\\n'
    'open Crypto.ARM64.Imported\\n'
    'open Crypto.RISCV64.SailPort\\n'
    'open Crypto.Baseline\\n'
).encode("utf-8")
DICTIONARIES = {b"z1:": DICTIONARY_V1, b"z2:": DICTIONARY_V2, b"z3:": DICTIONARY_V3}


def encode_dictionary(raw, prefix=b"z3:"):
    compressor = zlib.compressobj(9, zdict=DICTIONARIES[prefix])
    return prefix + base64.b85encode(compressor.compress(raw) + compressor.flush())


def canonical_bytes(manifest):
    return (json.dumps(manifest, separators=(",", ":"), sort_keys=True) + "\n").encode()


def compact_sources(raw):
    manifest = json.loads(raw)
    sources = manifest.pop("source_sha256")
    manifest["source_sha256_digest"] = hashlib.sha256(canonical_bytes(sources)).hexdigest()
    return base64.b64encode(gzip.compress(DIGESTED_SOURCES + canonical_bytes(manifest), mtime=0))


def expand_source_digest(raw, source_hashes):
    """Rebuild the canonical manifest from bytes read by the trusted verifier."""
    if not raw.startswith(DIGESTED_SOURCES):
        return raw
    manifest = json.loads(raw[len(DIGESTED_SOURCES):])
    if type(manifest) is not dict or "source_sha256" in manifest or "source_sha256_digest" not in manifest:
        raise ValueError("invalid compact expected source manifest")
    expected = manifest.pop("source_sha256_digest")
    sources = source_hashes()
    if hashlib.sha256(canonical_bytes(sources)).hexdigest() != expected:
        raise ValueError("externally selected source closure digest differs")
    manifest["source_sha256"] = sources
    return canonical_bytes(manifest)


def hash_sources(root, paths, digest):
    if any(path.is_symlink() or not path.is_file() or not path.resolve().is_relative_to(root) for path in paths):
        raise ValueError("expected proof sources must be regular files inside the candidate checkout")
    return {path.relative_to(root).as_posix(): digest(root, path) for path in paths}


def pack_sources(raw, source_table=None):
    """Use binary source hashes or refer to an externally supplied shared table."""
    manifest = json.loads(raw)
    sources = manifest["source_sha256"]
    manifest["source_sha256"] = sorted(sources)
    if source_table is not None:
        if any(source_table.get(name) != digest for name, digest in sources.items()):
            raise ValueError("source table does not cover the manifest")
        positions = {name: index for index, name in enumerate(sorted(source_table))}
        manifest["source_sha256"] = [positions[name] for name in manifest["source_sha256"]]
        return base64.b64encode(INDEXED_SOURCES + lzma.compress(canonical_bytes(manifest)))
    metadata = canonical_bytes(manifest)
    hashes = [bytes.fromhex(sources[name]) for name in manifest["source_sha256"]]
    if any(len(value) != SOURCE_HASH_LENGTH for value in hashes):
        raise ValueError("invalid source hash length")
    payload = struct.pack(">I", len(metadata)) + metadata + b"".join(hashes)
    return base64.b64encode(PACKED_SOURCES + lzma.compress(payload))


def unpack_sources(raw):
    payload = lzma.decompress(raw)
    (length,) = struct.unpack_from(">I", payload)
    manifest = json.loads(payload[4:4 + length])
    hashes = payload[4 + length:]
    names = source_paths(manifest)
    if len(hashes) != SOURCE_HASH_LENGTH * len(names):
        raise ValueError("invalid packed source hashes")
    manifest["source_sha256"] = {
        name: hashes[i:i + SOURCE_HASH_LENGTH].hex()
        for name, i in zip(names, range(0, len(hashes), SOURCE_HASH_LENGTH))
    }
    return canonical_bytes(manifest)


def source_paths(manifest):
    names = manifest["source_sha256"]
    if type(names) is not list or any(type(name) is not str for name in names) or names != sorted(set(names)):
        raise ValueError("invalid packed source paths")
    return names


def decode(encoded, shared_sources_b64=None):
    # A denser envelope keeps the full set of external manifests within the
    # repository variable budget. The selected SHA-256 still binds the same
    # decoded manifest. The colon is outside the legacy base64 alphabet.
    if isinstance(encoded, str):
        encoded = encoded.encode("ascii")
    if encoded[:3] in DICTIONARIES:
        payload = base64.b85decode(encoded[3:])
        if base64.b85encode(payload) != encoded[3:]:
            raise ValueError("noncanonical proof manifest transport")
        decoder = zlib.decompressobj(zdict=DICTIONARIES[encoded[:3]])
        try:
            raw = decoder.decompress(payload) + decoder.flush()
        except zlib.error as error:
            raise ValueError("invalid compressed proof manifest") from error
        if not decoder.eof or decoder.unused_data:
            raise ValueError("incomplete or trailing proof manifest data")
        return raw
    if encoded.startswith(b"b85:"):
        raw = base64.b85decode(encoded[4:])
        if base64.b85encode(raw) != encoded[4:] or not raw.startswith((b"\x1f\x8b", b"BZh")):
            raise ValueError("invalid compressed base85 proof manifest")
    else:
        raw = base64.b64decode(encoded, validate=True)
    if raw.startswith((REFERENCED_SOURCES, INDEXED_SOURCES)):
        indexed = raw.startswith(INDEXED_SOURCES)
        prefix = INDEXED_SOURCES if indexed else REFERENCED_SOURCES
        manifest = json.loads(lzma.decompress(raw[len(prefix):]))
        if shared_sources_b64 is None:
            shared_sources_b64 = "".join(
                os.environ.get(f"EXPECTED_SOURCE_TABLE_B64{suffix}", "")
                for suffix in ("", "_SUFFIX", "_TAIL", "_FINAL", "_EXTRA", "_END")
            )
        table = base64.b64decode(shared_sources_b64, validate=True)
        if not table.startswith(PACKED_SOURCES):
            raise ValueError("invalid shared source table")
        sources = json.loads(unpack_sources(table[len(PACKED_SOURCES):]))["source_sha256"]
        if indexed:
            keys = sorted(sources)
            positions = manifest["source_sha256"]
            if (type(positions) is not list
                    or any(type(index) is not int or not 0 <= index < len(keys) for index in positions)
                    or positions != sorted(set(positions))):
                raise ValueError("invalid shared source indices")
            names = [keys[index] for index in positions]
        else:
            names = source_paths(manifest)
            if not set(names) <= sources.keys():
                raise ValueError("source table does not cover the manifest")
        manifest["source_sha256"] = {name: sources[name] for name in names}
        return canonical_bytes(manifest)
    if raw.startswith(PACKED_SOURCES):
        return unpack_sources(raw[len(PACKED_SOURCES):])
    if raw.startswith(b"\x1f\x8b"):
        return gzip.decompress(raw)
    if raw.startswith(b"BZh"):
        return bz2.decompress(raw)
    return raw


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path", type=Path)
    parser.add_argument("--pack-sources", action="store_true", help="encode the input manifest and print its decoded SHA-256")
    args = parser.parse_args()
    if args.pack_sources:
        encoded = pack_sources(args.path.read_bytes())
        print(encoded.decode("ascii"))
        print(hashlib.sha256(decode(encoded)).hexdigest(), file=sys.stderr)
    else:
        args.path.write_bytes(decode(os.environ["EXPECTED_MANIFEST_B64"]))
