import Proofs.BlsG1Neg.X86SerialReturn

namespace Crypto.BlsG1Neg.X86Profiles
open X86 Crypto.Baseline
open Crypto.BlsG1Neg (copyRegion)
open Crypto.X86_64 (byteView byteView_read64 savedReg)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset frame_saved_word frame_saved_memory)
open Crypto.ARM64.Imported (caller_region_contains_offset)

private theorem saved_outside {accelerated : Bool} {base : Val} (c : Invocation accelerated base)
    (p : Val) (inside : (copyRegion (savedAddress c.cpu) 6).Contains p) :
    ¬(copyRegion (stageAddress c.cpu) 6).Contains p ∧ ¬(⟨linkAddress c.cpu, 8⟩ : Region).Contains p := by
  let s := c.cpu
  have n : (frameRegion s).base.toNat + 112 ≤ 2^64 := c.frameExtent
  rw [saved_frame] at inside
  change ((frameRegion s).base + 64#64).toNat ≤ p.toNat ∧
    p.toNat < ((frameRegion s).base + 64#64).toNat + 48 at inside
  rw [BitVec.toNat_add, show (64#64).toNat = 64 from rfl, Nat.mod_eq_of_lt (by omega)] at inside
  constructor
  · intro hit
    rw [stage_frame] at hit
    change ((frameRegion s).base + 8#64).toNat ≤ p.toNat ∧
      p.toNat < ((frameRegion s).base + 8#64).toNat + 48 at hit
    rw [BitVec.toNat_add, show (8#64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)] at hit
    omega
  · intro hit
    rw [link_frame] at hit
    change (frameRegion s).base.toNat ≤ p.toNat ∧ p.toNat < (frameRegion s).base.toNat + 8 at hit
    omega

set_option maxRecDepth 8192 in
theorem Invocation.savedRegisters {accelerated : Bool} {base : Val} (c : Invocation accelerated base)
    (i : Fin 6) : (complete accelerated c.cpu).regs.get (savedReg i) = c.cpu.regs.get (savedReg i) := by
  have child := c.childSerial
  have stack := child.2.2.2.1
  have returnAddress : (afterFp accelerated c.cpu).regs.get .rsp + 104#64 = c.cpu.regs.get .rsp := by
    rw [stack]; simp [stageAddress, BitVec.sub_add_cancel]
  have canon : canonical ((afterFp accelerated c.cpu).mem.readSize .q
      ((afterFp accelerated c.cpu).regs.get .rsp + 104#64)) = true := by
    rw [returnAddress, c.outerLink]; exact c.returnCanonical
  have done := frame_exit (afterFp accelerated c.cpu) child.2.1 canon
  change Returned _ (complete accelerated c.cpu) at done
  rw [done.saved, stack]
  unfold stageAddress
  have address : c.cpu.regs.get .rsp - 104#64 + 56#64 + BitVec.ofNat 64 (8 * (5 - i.val)) =
      savedBase c.cpu + BitVec.ofNat 64 (savedOffset i) := by
    simp only [savedBase, savedOffset]
    bv_decide
  rw [address]
  have same : (afterFp accelerated c.cpu).mem.readSize .q (savedBase c.cpu + BitVec.ofNat 64 (savedOffset i)) =
      (Crypto.HMACSHA256.X86_64.enteredFrame .key c.cpu).mem.readSize .q
        (savedBase c.cpu + BitVec.ofNat 64 (savedOffset i)) := by
    rw [byteView_read64, byteView_read64]
    apply read64_eq_of_cells
    intro j
    let p := savedBase c.cpu + BitVec.ofNat 64 (savedOffset i) + BitVec.ofNat 64 j.val
    have inside : (copyRegion (savedAddress c.cpu) 6).Contains p := by
      dsimp [p]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ c.yDomain.savedValid _ (by
        have vi := i.isLt
        have vj := j.isLt
        simp only [savedOffset, copyRegion]
        omega)
    have frame : (frameRegion c.cpu).Contains p := by
      apply frame_piece_inside c.cpu c.frameExtent 64 48 (by decide) (by decide) p
      simpa [saved_frame, copyRegion] using inside
    have outside : ¬(Crypto.BlsG1Neg.ARM64.wholePoint (xDestination c.cpu)).Contains p :=
      fun hit => c.frameDestination p ⟨frame, hit⟩
    have bounds := saved_outside c p inside
    exact c.childPreservesPushed p outside bounds.1 bounds.2
  exact same.trans (frame_saved_word .key c.cpu i)

#print axioms Invocation.savedRegisters
end Crypto.BlsG1Neg.X86Profiles
