import Proofs.Secp256k1Decompress

open Crypto.Baseline
open EthLib.Cryptography.Secp256k1 (Point)
open EthLib.Base.ByteOrder (toBE)

namespace Crypto.Secp256k1.Decompress

set_option maxRecDepth 20000
set_option maxHeartbeats 650000

private def expected (v : Vector UInt8 33) : Option (Vector UInt8 64) :=
  match (Point.decode ⟨v.toArray⟩).toOption with
  | some (.affine x y) => some (toBE 32 x.val ++ toBE 32 y.val)
  | _ => none

private theorem expected_eq (v : Vector UInt8 33) : reference v = expected v := by
  unfold expected reference
  cases (Point.decode ⟨v.toArray⟩).toOption with
  | none => rfl
  | some p => cases p <;> rfl

private def expectedOutput (v : Vector UInt8 33) (code : BitVec 64)
    (before after : Arm64.Memory) (dst : BitVec 64) : Prop :=
  match expected v with
  | none => code = 5#64 ∧ ∀ p, (Region.mk dst 64).Contains p → after.cells p = before.cells p
  | some bytes => code = 0#64 ∧ ∀ i : Fin 64,
      after.read8 (dst + BitVec.ofNat 64 i.val) = (bytes.get i).toBitVec

private theorem exposed {v : Vector UInt8 33} {code dst : BitVec 64} {m n : Arm64.Memory}
    (h : matchesOutput (reference v) code ⟨dst,64⟩ m n) : expectedOutput v code m n dst := by
  rw [expected_eq] at h
  unfold expectedOutput matchesOutput at *
  cases hv : expected v <;> rw [hv] at h <;> exact h

attribute [local irreducible] expectedOutput matchesOutput reference LiftX.bytesAt

namespace ARM64.secp256k1_decompress

example : Stateless.Equal specification.requirements := equal

example {base : BitVec 64} (c : Call base) (out : Arm64.State)
    (h : specification.result c out) :
    out.sp = c.cpu.sp ∧ out.pc = c.cpu.readReg64 .lr ∧
    expectedOutput (LiftX.bytesAt c.cpu.mem (c.cpu.readReg64 .x0)) (out.readReg64 .x0) c.cpu.mem out.mem (c.cpu.readReg64 .x1) := by
  refine ⟨h.stack,h.returns,?_⟩
  apply exposed
  have ok := h.functional
  unfold agrees inputBytes outputBuffer inputBuffer at ok
  exact ok

end ARM64.secp256k1_decompress

namespace X86_64.secp256k1_decompress

example : Stateless.Equal specification.requirements := equal

example {base : BitVec 64} (c : Call base) (out : X86.Cpu)
    (h : specification.result c out) :
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧ out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    expectedOutput (LiftX.bytesAt (Crypto.X86_64.byteView c.cpu.mem) (c.cpu.regs.get .rdi)) (out.regs.get .rax) (Crypto.X86_64.byteView c.cpu.mem) (Crypto.X86_64.byteView out.mem) (c.cpu.regs.get .rsi) := by
  refine ⟨h.stack,h.returns,?_⟩
  apply exposed
  have ok := h.functional
  unfold agrees inputBytes outputBuffer inputBuffer at ok
  exact ok

end X86_64.secp256k1_decompress

namespace RISCV64.secp256k1_decompress

example : Stateless.Equal sailTransfer.specification.requirements := equal

example {base : BitVec 64} (c : Call base) (out : Crypto.RISCV64.CPU)
    (h : symbolic.result c out) :
    out.reg 2 = c.cpu.reg 2 ∧ out.pc = c.cpu.reg 1 ∧
    expectedOutput (LiftX.bytesAt c.cpu.mem (c.cpu.reg 10)) (out.reg 10) c.cpu.mem out.mem (c.cpu.reg 11) := by
  refine ⟨h.stack,h.returns,?_⟩
  apply exposed
  have ok := h.functional
  unfold agrees inputBytes outputBuffer inputBuffer at ok
  exact ok

end RISCV64.secp256k1_decompress

end Crypto.Secp256k1.Decompress
