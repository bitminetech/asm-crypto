import Proofs.BlsFpPow.X86StandardLatch
import Proofs.BlsFpPow.X86AccumulatorProduct

namespace Crypto.BlsFpPow.X86_64.Standard

open X86
open Crypto.BlsFpMul (referenceValue)
open Crypto.BlsFp6Mul (fromFp)
open EthLib.Cryptography.Bls (Fp)

theorem table_value_product {accelerated : Bool} {base : Val} (c : Invocation accelerated base) (lhs rhs : Nat) :
    referenceValue (tableValue c lhs) (tableValue c rhs) = tableValue c (lhs + rhs) := by
  change referenceValue (fromFp (Fp.powNat (fpInput c) lhs)) (fromFp (Fp.powNat (fpInput c) rhs)) =
    fromFp (Fp.powNat (fpInput c) (lhs + rhs))
  rw [← encoded_product]
  congr 1
  apply EthLib.Cryptography.Montgomery.toZMod_injective
  change EthLib.Cryptography.Montgomery.toZMod ((fpInput c ^ lhs) * (fpInput c ^ rhs)) =
    EthLib.Cryptography.Montgomery.toZMod (fpInput c ^ (lhs + rhs))
  simp [EthLib.Cryptography.Montgomery.toZMod_mul, EthLib.Cryptography.Montgomery.toZMod_pow, pow_add]

theorem TableFrame.move {accelerated : Bool} {base : Val} {c : Invocation accelerated base} {s t : Cpu}
    (frame : TableFrame c s) (live : t.ms = none) (mem : t.mem = s.mem)
    (sp : t.regs.get .rsp = s.regs.get .rsp) (dst : t.regs.get .rbx = s.regs.get .rbx)
    (exp : t.regs.get .rbp = s.regs.get .rbp) : TableFrame c t :=
  ⟨sp.trans frame.stack, live, dst.trans frame.output, exp.trans frame.exponent,
    mem.symm ▸ frame.external, mem.symm ▸ frame.saved⟩

theorem Accumulator.move {accelerated : Bool} {base : Val} {c : Invocation accelerated base} {s t : Cpu} {power : Nat}
    (old : Accumulator c s power) (frame : TableFrame c t) (same : t.mem = s.mem) : Accumulator c t power := by
  refine ⟨frame, ?_, ?_⟩
  · change (Crypto.BlsFpMul.X86_64.readLimbs t.mem (slot c.cpu 0).base).value = _
    rw [same]
    exact old.value
  · intro i positive
    change (Crypto.BlsFpMul.X86_64.readLimbs t.mem (slot c.cpu (digitSlot i)).base).value = _
    rw [same]
    exact old.entries i positive

end Crypto.BlsFpPow.X86_64.Standard
