import Proofs.Secp256k1LiftX

open Crypto.Baseline
open EthLib.Cryptography.Secp256k1 (Fp Point)
open EthLib.Base.ByteOrder (toLE)

namespace Crypto.Secp256k1.LiftX

set_option maxRecDepth 20000
set_option maxHeartbeats 170000

private def residue (x : Nat) := x * 2^256 % Fp.modulus

private def expected (v : Vector UInt8 33) : Option (Vector UInt8 96) :=
  match (Point.decode ⟨v.toArray⟩).toOption with
  | some (.affine x y) =>
    some (toLE 32 (residue x.val) ++ toLE 32 (residue y.val) ++ toLE 32 (residue 1))
  | _ => none

private theorem scaled (x : Nat) : (PublicKey.scaled x).raw.val = residue x :=
  EthLib.Cryptography.Word64.rawOfNat_val _ ((Nat.mod_lt _ (by decide +kernel : 0 < Fp.modulus)).trans
    (by decide +kernel))

private theorem reference_eq (v : Vector UInt8 33) : reference v = expected v := by
  unfold reference lift peer expected
  cases (Point.decode ⟨v.toArray⟩).toOption with
  | none => rfl
  | some p =>
    cases p
    · rfl
    · simp only [Option.map_some,PointAdd.encode,project,scaled]

private def matchesOutput (v : Vector UInt8 33) (code : BitVec 64) (m : Arm64.Memory) (dst : BitVec 64) :=
  let words := Crypto.P256.ModAdd.ARM64.readLimbs m
  match expected v with
  | none => code = 5#64
  | some bytes => code = 0#64 ∧
      toLE 32 (words dst).value ++ toLE 32 (words (dst + 32#64)).value ++
        toLE 32 (words (dst + 64#64)).value = bytes

namespace ARM64.secp256k1_lift_x

attribute [local irreducible] agrees reference expected inputBytes pointBytes

example : Stateless.Equal specification.requirements := equal

example {base : BitVec 64} (c : Call base) (out : Arm64.State)
    (h : specification.result c out) :
    out.sp = c.cpu.sp ∧ out.pc = c.cpu.readReg64 .lr ∧
    matchesOutput (bytesAt c.cpu.mem (c.cpu.readReg64 .x0)) (out.readReg64 .x0) out.mem (c.cpu.readReg64 .x1) := by
  refine ⟨h.stack,h.returns,?_⟩
  have ok := Outcome.functional (c := c) (out := out) h
  unfold agrees at ok
  rw [reference_eq] at ok
  simp only [matchesOutput]
  simp only [inputBytes,inputBuffer,outputBuffer,pointBytes] at ok
  split at ok <;> rename_i hcase <;> rw [hcase] <;> exact ok

end ARM64.secp256k1_lift_x

namespace X86_64.secp256k1_lift_x

attribute [local irreducible] agrees reference expected inputBytes pointBytes

example : Stateless.Equal specification.requirements := equal

example {base : BitVec 64} (c : Call base) (out : X86.Cpu)
    (h : specification.result c out) :
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧ out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    matchesOutput (bytesAt (Crypto.X86_64.byteView c.cpu.mem) (c.cpu.regs.get .rdi)) (out.regs.get .rax) (Crypto.X86_64.byteView out.mem) (c.cpu.regs.get .rsi) := by
  refine ⟨h.stack,h.returns,?_⟩
  have ok := Outcome.functional (c := c) (out := out) h
  unfold agrees at ok
  rw [reference_eq] at ok
  simp only [matchesOutput]
  simp only [inputBytes,inputBuffer,outputBuffer,pointBytes] at ok
  split at ok <;> rename_i hcase <;> rw [hcase] <;> exact ok

end X86_64.secp256k1_lift_x

namespace RISCV64.secp256k1_lift_x

attribute [local irreducible] agrees reference expected inputBytes pointBytes

example : Stateless.Equal sailTransfer.specification.requirements := equal

example {base : BitVec 64} (c : Call base) (out : Crypto.RISCV64.CPU)
    (h : symbolic.result c out) :
    out.reg 2 = c.cpu.reg 2 ∧ out.pc = c.cpu.reg 1 ∧
    matchesOutput (bytesAt c.cpu.mem (c.cpu.reg 10)) (out.reg 10) out.mem (c.cpu.reg 11) := by
  refine ⟨h.stack,h.returns,?_⟩
  have ok := Outcome.functional (c := c) (out := out) h
  unfold agrees at ok
  rw [reference_eq] at ok
  simp only [matchesOutput]
  simp only [inputBytes,inputBuffer,outputBuffer,pointBytes] at ok
  split at ok <;> rename_i hcase <;> rw [hcase] <;> exact ok

end RISCV64.secp256k1_lift_x

end Crypto.Secp256k1.LiftX
