import Proofs.BlsFpPow.ARMScanStart
import Proofs.BlsFpPow.ARMOutput

namespace Crypto.BlsFpPow.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpMul (referenceValue)
open Crypto.BlsFp6Mul (fromFp)
open EthLib.Cryptography (Montgomery)
open EthLib.Cryptography.Bls (Fp)

structure Accumulator {base : Word} (c : Invocation base) (s : State) (n : Nat) : Prop where
  frame : SeedFrame c s
  entries : ∀ i : Fin 16, (readWords s.mem (slot c.cpu (tableSlot i)).base).value = tableValue c i.val
  value : (readWords s.mem (slot c.cpu 0).base).value = tableValue c n

theorem Accumulator.reduced {base : Word} {c : Invocation base} {s : State} {n : Nat}
    (a : Accumulator c s n) : (readWords s.mem (slot c.cpu 0).base).value < Crypto.BlsFpNeg.modulus := by
  rw [a.value]
  exact (Fp.powNat (fpInput c) n).lt

theorem Accumulator.move {base : Word} {c : Invocation base} {s t : State} {n : Nat}
    (a : Accumulator c s n) (memory : t.mem = s.mem) (stack : t.sp = s.sp)
    (running : t.status = .Running) (result : t.readReg64 .x19 = s.readReg64 .x19)
    (exponent : t.readReg64 .x20 = s.readReg64 .x20) : Accumulator c t n := by
  refine ⟨⟨a.frame.working.move memory stack, a.frame.saved.same memory, running,
    result.trans a.frame.destination, exponent.trans a.frame.exponent⟩, ?_, ?_⟩
  · intro i
    rw [memory]
    exact a.entries i
  · rw [memory]
    exact a.value

theorem table_product {base : Word} (c : Invocation base) (a b : Nat) :
    referenceValue (tableValue c a) (tableValue c b) = tableValue c (a + b) := by
  unfold tableValue
  rw [← encoded_product]
  congr 1
  apply Montgomery.toZMod_injective
  change Montgomery.toZMod ((fpInput c ^ a) * (fpInput c ^ b)) =
    Montgomery.toZMod (fpInput c ^ (a + b))
  rw [Montgomery.toZMod_mul, Montgomery.toZMod_pow, Montgomery.toZMod_pow, Montgomery.toZMod_pow, pow_add]

theorem slot_zero {base : Word} (c : Invocation base) : (slot c.cpu 0).base = localBase c.cpu := by
  rw [slot_base]
  change localBase c.cpu + 0#64 = _
  exact BitVec.add_zero _

theorem accumulator_apart {base : Word} (c : Invocation base) (index : Fin 16) :
    (slot c.cpu 0).Disjoint (slot c.cpu (tableSlot index)) :=
  slot_separated c (by change 0 < index.val + 1; omega)

theorem CopyAccess.stack_from_slot {base : Word} (c : Invocation base) {s : State} (w : WorkingMemory c s)
    (dst src : Slot) (separated : (slot c.cpu dst).Disjoint (slot c.cpu src)) :
    CopyAccess s (slot c.cpu dst).base (slot c.cpu src).base := by
  refine ⟨slot_valid c dst, slot_valid c src, .inr separated, ?_, ?_⟩
  · intro i
    exact w.stackRead _ (slot_valid c src) (fun _ => slot_in_stack c src) _ (by change _ ≤ 48; have := i.isLt; omega)
  · intro i
    exact w.stackWrite _ (slot_valid c dst) (fun _ => slot_in_stack c dst) _ (by change _ ≤ 48; have := i.isLt; omega)

end Crypto.BlsFpPow.ARM64
