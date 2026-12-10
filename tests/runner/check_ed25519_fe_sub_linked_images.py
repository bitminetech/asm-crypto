"""Bind subtraction code in baseline and accelerated archives and linked artifacts."""
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
from check_x25519_add_linked_images import (check as baseline_check, model_code, loaded_code,
    pe_code, macho_code, sha256)
from check_arm64_artifacts import require
from check_hmac_linked_images import read_images
from check_x86_sha256_artifacts import archive_binding
from check_bls_fp6_neg_linked_images import relink

LAYOUT = {'arm64': ('ARM64.instructions', 183, 84), 'x86_64': ('X86_64.instructions', 62, 78),
          'riscv64': ('RISCV64.instructions', 243, 198)}
LEAF = 'crypto_ed25519_fe_sub'
EXPORT = 'crypto_ed25519_public_key'

def check(build, nm, root):
    evidence = baseline_check(build, nm, root, member='ed25519.o', exported_name=EXPORT,
        leaf=LEAF, image='lean/Models/Ed25519SubImage.lean', layout=LAYOUT)
    rv_source = (root / "lean/Proofs/Ed25519Sub/RISCV64Ambient.lean").read_text()
    suffix = re.findall(r"suffix : call.cpu.mem.read16 \(base \+ 198#64\) = 0x([0-9a-f]{4})", rv_source)
    require(suffix == ["0001"], "RISC-V theorem fetch suffix differs")
    expected_tail = bytes.fromhex("0100")
    rv_dir = build / "linux-riscv64"
    _, rv_bytes = read_images(rv_dir / "runner", nm, 243, 0, 0, {LEAF: (LEAF, "t")},
                              extended={LEAF: (198, 200)})[LEAF]
    require(rv_bytes[198:] == expected_tail, "RISC-V runner return fetch suffix differs")
    with TemporaryDirectory() as td:
        rv_relink = Path(td) / "rv-relink"
        subprocess.run(["ld.lld", "--entry=" + EXPORT, "-Ttext=0x220000",
                        rv_dir / "ed25519.o", rv_dir / "libasm-crypto.a", "-o", rv_relink],
                       check=True, capture_output=True)
        _, rv_bytes = read_images(rv_relink, nm, 243, 0, 0, {LEAF: (LEAF, "t")},
                                  extended={LEAF: (198, 200)})[LEAF]
        require(rv_bytes[198:] == expected_tail, "RISC-V relink return fetch suffix differs")
    evidence["linux-riscv64"]["fetch_suffix"] = expected_tail.hex()
    source = (root / 'lean/Models/Ed25519SubImage.lean').read_text()
    with TemporaryDirectory() as td:
        for isa in ('arm64', 'x86_64'):
            name, machine, size = LAYOUT[isa]
            expected = model_code(source, name, size)
            for osname in ('linux', 'windows', 'macos'):
                directory = build / f'{osname}-{isa}'
                archive_path = directory / 'libasm-crypto-sha.a'
                archive = archive_path.read_bytes()
                obj = (directory / 'ed25519.o').read_bytes()
                export = ('_' if osname == 'macos' else '') + EXPORT
                member = archive_binding(osname, archive, obj, export.encode(), 'ed25519.o')
                probe = Path(td) / (directory.name + '-sha')
                relink(isa, osname, archive_path, probe, export, 'ld.lld', 'lld-link', 'ld64.lld')
                reader = (lambda p: loaded_code(p, machine, size, nm, leaf=LEAF)) if osname == 'linux' else (lambda p: pe_code(p, isa, size, nm, leaf=LEAF)) if osname == 'windows' else (lambda p: macho_code(p, isa, size, nm, leaf=LEAF))
                entry, code = reader(probe)
                require(code == expected, f'{probe}: accelerated subtraction differs from Lean image')
                record = {'archive_entry': member, 'archive_sha256': sha256(archive),
                          'relink_entry': entry, 'relink_sha256': sha256(probe.read_bytes()),
                          'local_code_sha256': sha256(code)}
                if osname != 'macos':
                    runner = directory / ('runner-sha.exe' if osname == 'windows' else 'runner-sha')
                    entry, code = reader(runner)
                    require(code == expected, f'{runner}: accelerated subtraction differs from Lean image')
                    record.update(runner_entry=entry, runner_sha256=sha256(runner.read_bytes()))
                evidence[directory.name + '-sha'] = record
    return evidence
