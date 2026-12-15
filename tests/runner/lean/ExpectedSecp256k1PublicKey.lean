import Proofs.Secp256k1PublicKey

open Crypto.Baseline
open EthLib.Cryptography.Secp256k1 (Fn Point)
open EthLib.Base.ByteOrder (ofBE)

namespace Crypto.Secp256k1.PublicKey

private def expected (k : Nat) : Option ByteArray :=
  if h : 0 < k ∧ k < Fn.modulus then
    some ((Point.mul ⟨k, h.2⟩ Point.generator).encodeCompressed)
  else none

private def matchesKey (k : Nat) (read : Fin 33 → BitVec 8) (unchanged : Prop) : Prop :=
  match expected k with
  | none => unchanged
  | some encoded => ∃ data : Vector UInt8 33, ByteArray.mk data.toArray = encoded ∧
      ∀ i, read i = (data.get i).toBitVec

private theorem status_ok (k : Nat) : (derive k).isSome = (expected k).isSome := by
  have h := congrArg Option.isSome (derive_eq_ethlib k)
  simpa only [Option.isSome_map] using h

namespace ARM64.secp256k1_public_key

example : Stateless.Equal specification.requirements := equal

example {base : Address} (c : Call base) (out : Arm64.State) (h : specification.result c out) :
    let k := ofBE (Crypto.Kzg.FrFromDigest.digestAt c.cpu.mem (c.cpu.readReg64 .x0)).toList
    out.readReg64 .x0 = (if (expected k).isSome then 0#64 else 4#64) ∧
    out.sp = c.cpu.sp ∧ out.pc = c.cpu.readReg64 .lr ∧
    matchesKey k (fun i => out.mem.read8 (c.cpu.readReg64 .x1 + BitVec.ofNat 64 i.val))
      (∀ p, (output c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p) := by
  refine ⟨?_, h.stack, h.returns, h.upstream h.output⟩
  rw [h.status, ← status_ok]
  rfl

end ARM64.secp256k1_public_key

namespace X86_64.secp256k1_public_key

example : Stateless.Equal specification.requirements := equal

example {base : Address} (c : Call base) (out : X86.Cpu) (h : specification.result c out) :
    let k := ofBE (Crypto.Kzg.FrFromDigest.digestAt (Crypto.X86_64.byteView c.cpu.mem) (c.cpu.regs.get .rdi)).toList
    out.regs.get .rax = (if (expected k).isSome then 0#64 else 4#64) ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧ out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    matchesKey k (fun i => out.mem.read (c.cpu.regs.get .rsi + BitVec.ofNat 64 i.val))
      (∀ p, (output c.cpu).Contains p → out.mem.read p = c.cpu.mem.read p) := by
  refine ⟨?_, h.stack, h.returns, h.upstream h.output⟩
  rw [h.status, ← status_ok]
  rfl

end X86_64.secp256k1_public_key

namespace RISCV64.secp256k1_public_key

example : Stateless.Equal specification.requirements := equal

example {base : Address} (c : SailCall base) (out : Crypto.RISCV64.CPU) (h : specification.result c out) :
    let k := ofBE (Crypto.Kzg.FrFromDigest.digestAt c.cpu.mem (c.cpu.reg 10#5)).toList
    out.reg 10#5 = (if (expected k).isSome then 0#64 else 4#64) ∧
    out.reg 2#5 = c.cpu.reg 2#5 ∧ out.pc = c.cpu.reg 1#5 ∧
    matchesKey k (fun i => out.mem.read8 (c.cpu.reg 11#5 + BitVec.ofNat 64 i.val))
      (∀ p, (output c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p) := by
  refine ⟨?_, h.stack, h.pc, h.upstream h.output⟩
  rw [h.status, ← status_ok]
  rfl

end RISCV64.secp256k1_public_key

end Crypto.Secp256k1.PublicKey
