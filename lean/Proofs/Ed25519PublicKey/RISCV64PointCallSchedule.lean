import Proofs.Ed25519PublicKey.RISCV64PointCallSequence
import Proofs.Ed25519PublicKey.RISCV64PointFieldResult

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64 (Op execute)

def callStart (f : PointOperation) (i : Nat) : Nat := ((f.code.take (f.callAt i).firstParcel).map Array.size).sum

theorem preparedWidth (f : PointOperation) (i : Fin f.callCount) :
    callStart f i.val + (((f.callAt i.val).prepare).map Op.width).sum = (f.callAt i.val).callOffset := by
  cases f
  · exact (show ∀ j : Fin 18, callStart .addition j.val + (((PointOperation.addition.callAt j.val).prepare).map Op.width).sum =
      (PointOperation.addition.callAt j.val).callOffset by decide +kernel) i
  · exact (show ∀ j : Fin 14, callStart .doubling j.val + (((PointOperation.doubling.callAt j.val).prepare).map Op.width).sum =
      (PointOperation.doubling.callAt j.val).callOffset by decide +kernel) i

private theorem afterCallOffset (f : PointOperation) (i : Nat) (fit : i + 1 < f.callCount) :
    callStart f (i + 1) = (f.callAt i).callOffset + 4 := by
  cases f
  · change i + 1 < 18 at fit
    exact (show ∀ j : Fin 17, callStart .addition (j.val + 1) =
      (PointOperation.addition.callAt j.val).callOffset + 4 by decide +kernel) ⟨i, by omega⟩
  · change i + 1 < 14 at fit
    exact (show ∀ j : Fin 13, callStart .doubling (j.val + 1) =
      (PointOperation.doubling.callAt j.val).callOffset + 4 by decide +kernel) ⟨i, by omega⟩

private theorem returnEven (f : PointOperation) (i : Fin f.callCount) :
    ((f.callAt i.val).callOffset + 4) % 2 = 0 := by
  cases f
  · exact (show ∀ j : Fin 18, ((PointOperation.addition.callAt j.val).callOffset + 4) % 2 = 0 by decide +kernel) i
  · exact (show ∀ j : Fin 14, ((PointOperation.doubling.callAt j.val).callOffset + 4) % 2 = 0 by decide +kernel) i

private theorem callResult (f : PointOperation) (s : CPU) (base : Addr) (aligned : base.toNat % 2 = 0)
    (i : Fin f.callCount) (pc : s.pc = base + BitVec.ofNat 64 (callStart f i.val)) :
    PointFieldCallResult (f.callAt i.val) base s ((f.callAt i.val).returned f s) := by
  let call := f.callAt i.val
  have prepared := prepare_context call s
  apply pointFieldCall_result f call base s
  · rw [prepared.pc, pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [preparedWidth f i]
  · rw [BitVec.add_assoc, ← show BitVec.ofNat 64 4 = 4#64 from rfl, ← BitVec.ofNat_add]
    have even : (call.callOffset + 4) % 2 = 0 := returnEven f i
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    change ((base.toNat + (call.callOffset + 4) % 2^64) % 2^64) % 2 = 0
    omega

structure PointCallSchedule (f : PointOperation) (base : Addr) (s : CPU) : Prop where
  steps : ∀ i : Fin f.callCount,
    PointFieldCallResult (f.callAt i.val) base (fieldCallsRun f s i.val) (fieldCallsRun f s (i.val + 1))
  keeps : ∀ n ≤ f.callCount, ∀ r : Reg, fieldKeeps r → (fieldCallsRun f s n).reg r = s.reg r

theorem callAtPC (f : PointOperation) (base : Addr) (s : CPU)
    (aligned : base.toNat % 2 = 0) (start : s.pc = base + BitVec.ofNat 64 (callStart f 0))
    (n : Nat) (fit : n < f.callCount) :
    (fieldCallsRun f s n).pc = base + BitVec.ofNat 64 (callStart f n) := by
  induction n with
  | zero => exact start
  | succ n ih =>
    have one := callResult f (fieldCallsRun f s n) base aligned ⟨n, by omega⟩ (ih (by omega))
    change ((f.callAt n).returned f (fieldCallsRun f s n)).pc = _
    rw [one.pc, afterCallOffset f n fit, BitVec.ofNat_add, BitVec.add_assoc]

theorem pointCallSchedule (f : PointOperation) (base : Addr) (s : CPU) (aligned : base.toNat % 2 = 0)
    (start : s.pc = base + BitVec.ofNat 64 (callStart f 0)) :
    PointCallSchedule f base s := by
  have steps (i : Fin f.callCount) :
      PointFieldCallResult (f.callAt i.val) base (fieldCallsRun f s i.val) (fieldCallsRun f s (i.val + 1)) :=
    callResult f (fieldCallsRun f s i.val) base aligned i (callAtPC f base s aligned start _ i.isLt)
  refine ⟨steps, ?_⟩
  intro n within r preserve
  induction n with
  | zero => rfl
  | succ n ih =>
    exact ((steps ⟨n, by omega⟩).registers r preserve).trans (ih (by omega))

end Crypto.Ed25519.PublicKey.RISCV64
