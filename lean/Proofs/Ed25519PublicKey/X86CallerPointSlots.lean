import Proofs.Ed25519PublicKey.X86CallerPointRoundCore

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Ed25519.PublicKey.RISCV64 (PointOperation DataArg)

private def coreOutputOffset : PointOperation → Nat
  | .addition => 768
  | .doubling => 448

private def coreSlotAddress (op : PointOperation) (arg : DataArg) : Nat :=
  match arg with
  | .stack offset => offset
  | .result offset => coreOutputOffset op + offset

private theorem coreSlotWord (op : PointOperation) :
    ∀ i : Fin op.slots.length,
      coreSlotAddress op op.slots[i.val] % 32 = 0 ∧
      slotFits op op.slots[i.val] ∧
      coreSlotAddress op op.slots[i.val] < 900 := by
  cases op <;> decide +kernel

private theorem sizeBeforeOutput (op : PointOperation) :
    coreLocalBytes op < coreOutputOffset op := by cases op <;> decide

private theorem offsetInjective {op : PointOperation} {a b : DataArg}
    (left : slotFits op a) (right : slotFits op b) (same : coreSlotAddress op a = coreSlotAddress op b) : a = b := by
  have edge := sizeBeforeOutput op
  cases a <;> cases b <;> simp only [slotFits, coreSlotAddress, DataArg.stack.injEq, DataArg.result.injEq] at *
  · exact same
  · omega
  · omega
  · omega

private theorem slotAddress_binding {op base auth s} (m : PointFieldWindows op base auth s) (a : DataArg) :
    fieldArgument a s = s.regs.get .rsp + BitVec.ofNat 64 (coreSlotAddress op a) := by
  cases a
  · rfl
  · rename_i offset
    change s.regs.get .rbx + BitVec.ofNat 64 offset =
      s.regs.get .rsp + BitVec.ofNat 64 (coreOutputOffset op + offset)
    rw [m.output, BitVec.ofNat_add, BitVec.add_assoc]
    cases op <;> rfl

private theorem absoluteSlot (op : PointOperation) (sp : Val) (arg : DataArg) (j : Fin 32) :
    sp + BitVec.ofNat 64 (coreSlotAddress op arg) + BitVec.ofNat 64 j.val =
      sp + BitVec.ofNat 64 (coreSlotAddress op arg + j.val) := by
  rw [BitVec.ofNat_add, BitVec.add_assoc]

private theorem aboveScratch (sp : Val) (off n : Nat) (offFit : off < 1024) (scratchFit : n ≤ 80) :
    n ≤ (sp + BitVec.ofNat 64 off - (sp - BitVec.ofNat 64 n)).toNat := by
  have m : sp + BitVec.ofNat 64 off - (sp - BitVec.ofNat 64 n) = BitVec.ofNat 64 (off + n) := by
    apply BitVec.sub_eq_iff_eq_add.mpr
    rw [BitVec.ofNat_add]
    calc
      sp + BitVec.ofNat 64 off =
        ((sp - BitVec.ofNat 64 n) + BitVec.ofNat 64 n) + BitVec.ofNat 64 off := by rw [BitVec.sub_add_cancel]
      _ = _ := by ac_rfl
  rw [m, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem callerPointSlots_fromWindows {op base auth s} (m : PointFieldWindows op base auth s) : PointSlots op s := by
  have info (a : DataArg) (member : a ∈ op.slots) :
      coreSlotAddress op a % 32 = 0 ∧ slotFits op a ∧ coreSlotAddress op a < 900 := by
    obtain ⟨i, bound, eq⟩ := List.mem_iff_getElem.mp member
    rw [← eq]
    exact coreSlotWord op ⟨i, bound⟩
  refine ⟨?_, ?_, ?_⟩
  · intro a aMember b bMember diff j
    have pa := info a aMember
    have pb := info b bMember
    have different : coreSlotAddress op a ≠ coreSlotAddress op b := fun h => diff (offsetInjective pa.2.1 pb.2.1 h)
    have hi := j.isLt
    have apart : coreSlotAddress op a + j.val < coreSlotAddress op b ∨
        coreSlotAddress op b + 32 ≤ coreSlotAddress op a + j.val := by
      obtain ⟨a32, _, aBound⟩ := pa
      obtain ⟨b32, _, bBound⟩ := pb
      omega
    rw [slotAddress_binding m a, slotAddress_binding m b, absoluteSlot]
    exact slotGap _ _ _ (by have := pa.2.2; omega) (by have := pb.2.2; omega) 32 (by decide) apart
  · intro a member j
    have f := (info a member).2.2
    have hj := j.isLt
    rw [slotAddress_binding m a, absoluteSlot]
    exact aboveScratch _ (coreSlotAddress op a + j.val) 8 (by omega) (by decide)
  · intro a member j
    have f := (info a member).2.2
    have hj := j.isLt
    rw [slotAddress_binding m a, absoluteSlot]
    exact (show 64 ≤ 80 from by decide).trans (aboveScratch _ (coreSlotAddress op a + j.val) 80 (by omega) (by decide))

end Crypto.Ed25519.PublicKey.X86_64
