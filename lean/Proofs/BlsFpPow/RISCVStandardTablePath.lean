import Proofs.BlsFpPow.RISCVStandardTableCode

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.BlsFpPow.RISCV64 (Op execute copyLoop runCopy Copied)

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort (ChunkCodePlacement)
open Crypto.Keccak256 (byteLength)

theorem table_init_path {base : Addr} (c : Invocation base) {s : CPU}
    (pc : s.pc = base + BitVec.ofNat 64 122) (code : Code base s)
    (place : ChunkCodePlacement Crypto.BlsFpPow.Standard.riscvInstructions base s.mem) :
    Serial base s (observations tableInit s) (execute tableInit s) :=
  checked_fragment table_layout.1 code place
    (fetch_linear c tableInit 122 s pc (by decide) (by decide +kernel) place table_init_linear)

theorem table_args_path {base : Addr} (c : Invocation base) {s : CPU}
    (pc : s.pc = base + BitVec.ofNat 64 128) (code : Code base s)
    (place : ChunkCodePlacement Crypto.BlsFpPow.Standard.riscvInstructions base s.mem) :
    Serial base s (observations tableArgs s) (execute tableArgs s) :=
  checked_fragment table_layout.2.1 code place
    (fetch_linear c tableArgs 128 s pc (by decide) (by decide +kernel) place table_args_linear)

set_option maxRecDepth 16000 in
theorem table_latch_path {base : Addr} (c : Invocation base) {s : CPU}
    (pc : s.pc = base + BitVec.ofNat 64 140) (code : Code base s)
    (place : ChunkCodePlacement Crypto.BlsFpPow.Standard.riscvInstructions base s.mem) :
    Serial base s (observations tableLatch s) (execute tableLatch s) := by
  have head := fetch_linear c tableAdvance 140 s pc (by decide) (by decide +kernel) place table_advance_linear
  let ready := execute tableAdvance s
  have after := table_advance_effect s
  have atJump : ready.pc = base + BitVec.ofNat 64 148 := by
    rw [after.pc, pc, BitVec.add_assoc]
    rfl
  have readyPlace : ChunkCodePlacement Crypto.BlsFpPow.Standard.riscvInstructions base ready.mem := after.memory.symm ▸ place
  have fetch := fetch_one c atJump (by decide) (by decide +kernel) readyPlace table_jump_fetch
  have all : operandsAllowed base tableLatch 140 s :=
    operands_append base tableAdvance [tableJump] 140 s ⟨head, atJump, fetch, trivial⟩
  exact checked_fragment table_layout.2.2.1 code place all

theorem scan_init_path {base : Addr} (c : Invocation base) {s : CPU}
    (pc : s.pc = base + BitVec.ofNat 64 152) (code : Code base s)
    (place : ChunkCodePlacement Crypto.BlsFpPow.Standard.riscvInstructions base s.mem) :
    Serial base s [scanInit.accesses s] (scanInit.step s) :=
  Serial.single table_layout.2.2.2 pc code place
    (fetch_one c pc (by decide) (by decide +kernel) place scan_init_fetch.toFetchOnly)

end Crypto.BlsFpPow.RISCV64.Standard
