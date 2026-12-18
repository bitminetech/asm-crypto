import Proofs.BlsSimpleSwu.ARMCurveGeometry

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
namespace Crypto.BlsSimpleSwu.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice_valid)
open Crypto.BlsSwuG.ARM64 (inputArea outputArea)
open Crypto.BlsSwuG.ARM64 renaming layout → curveLayout, frame → curveFrame

variable {base : Address} {s : State} {second : Bool}

theorem curve_literal {p : Address} (h : BlsSwuG.ARM64.constantMember (curveAt base) p) :
    literalMember base p := by
  rcases h with m | m | ⟨op,m⟩
  · exact ⟨.curveSquared,m⟩
  · exact ⟨.curveModulus,m⟩
  · cases op; exact ⟨.curveAdd,m⟩

def curveInvocation (c : Invocation base) (p : CurveReady base c.cpu s second) :
    BlsSwuG.ARM64.Invocation (curveAt base) := by
  let e := entered (curveSite second) s
  have v := layout_valid c
  have call := entered_effect (curveSite second) base s p.cursor.pc
  have geo := curve_geometry p
  have ctx := (LocalState.call (site := curveSite second) p.toLocalState).2
  have child (a : Address) (m : (curveFrame e).Contains a) : (frame c.cpu).Contains a :=
    local_inside c 0 1456 (by decide) (show (layout base c.cpu).child.Contains a from geo.scratch ▸ m)
  have dest (a : Address) (m : (outputArea e).Contains a) : (frame c.cpu).Contains a :=
    slot_inside c 4 (geo.dst ▸ m)
  have exclusive (a : Address) (h : (BlsSwuG.ARM64.scope (curveAt base) e).exclusive a) :
      (frame c.cpu).Contains a := h.elim (dest a) (child a)
  have aligned : (curveAt base).toNat % 8 = 0 := by
    rw [curveAt, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64), Nat.add_mod, c.alignedPC]
    decide +kernel
  refine {
    cpu := e
    pc := geo.pc
    live := call.live.trans p.cursor.live
    alignedPC := by omega
    alignedSP := by
      change (e.sp &&& 15#64 == 0#64) = true
      rw [call.stack,p.cursor.stack,working_aligned c]
      rfl
    alignedReturn := by rw [call.link]; exact child_return_aligned c (curveSite second)
    alignedInput := ?_
    alignedOutput := by
      change (outputArea e).base.toNat % 8 = 0
      rw [geo.dst]; exact operand_aligned c (.work 4)
    stackAvailable := ?_
    validInput := ?_
    validOutput := geo.dst.symm ▸ Operand.valid v (.work 4)
    inputOutput := ?_
    inputStack := ?_
    outputStack := by
      rw [geo.dst,geo.scratch]
      exact fun a h => Operand.apart v (.work 4) a ⟨h.2,h.1⟩
    validCode := fun i => c.validCode (.curve i)
    loaded := fun i => ctx.loaded (.curve i)
    alignedBase := aligned
    poolValid := c.validLiteral .curveModulus
    scalarPoolValid := by intro op; cases op; exact c.validLiteral .curveAdd
    scalarPoolAligned := by intro op; cases op; exact c.alignedLiteral .curveAdd
    scalarModuli := by
      intro op; cases op
      exact (ctx.literal_words c .curveAdd (Nat.le_refl 48)).trans (c.constants.directModulus .curveAdd (by simp))
    poolModulus := (ctx.literal_words c .curveModulus (by change 48 ≤ 56; decide)).trans
      (c.constants.directModulus .curveModulus (by simp))
    poolInverse := (ctx.literal_word c .curveModulus 48 (by change 56 ≤ 56; decide)).trans
      (c.constants.mulInverse .curveModulus (by simp))
    validSquare := c.validLiteral .curveSquared
    noCodeWrite := fun a h ⟨i,m⟩ => c.separated a (.inr (exclusive a h)) (.inr (.inl ⟨.curve i,m⟩))
    noConstantWrite := fun a h m => c.separated a (.inr (exclusive a h)) (.inr (.inr (curve_literal m)))
    readInput := ?_
    readOutput := by rw [geo.dst]; exact operand_read c ctx (.work 4)
    writeOutput := fun a h => ctx.write a (c.writeFrame a (dest a h))
    readStack := fun a h => ctx.read a (c.readFrame a (child a h))
    writeStack := fun a h => ctx.write a (c.writeFrame a (child a h))
    readConstants := ?_
    parameters := curve_parameters c p
    squareValue := ?_ }
  · intro b
    change (inputArea e b).base.toNat % 8 = 0
    cases b
    · rw [geo.src]; exact operand_aligned c (.work 5)
    · rw [geo.constants,curve_table_base]; exact c.alignedLiteral .table
  · rw [call.stack, p.cursor.stack, workingStack, BitVec.toNat_sub_of_le (by
      simpa only [BitVec.le_def, show (976#64).toNat = 976 from rfl] using
        Nat.le_trans (by decide : 976 ≤ 2432) c.stackAvailable)]
    have enough := c.stackAvailable
    change 1456 ≤ c.cpu.sp.toNat - 976
    omega
  · intro b; cases b
    · rw [geo.src]; exact Operand.valid v (.work 5)
    · rw [geo.constants]; exact regionSlice_valid _ 0 192 (c.validLiteral .table) (by change 192 ≤ 288; decide)
  · intro b; cases b
    · rw [geo.src,geo.dst]
      exact Operand.distinct v (i := 5) (a := .work 4) (by decide)
    · rw [geo.constants]
      exact fun a h => c.separated a (.inr (dest a h.2)) (.inr (.inr ⟨.table,curve_table_inside c h.1⟩))
  · intro b; cases b
    · rw [geo.src,geo.scratch]
      exact fun a h => Operand.apart v (.work 5) a ⟨h.2,h.1⟩
    · rw [geo.constants]
      exact fun a h => c.separated a (.inr (child a h.2)) (.inr (.inr ⟨.table,curve_table_inside c h.1⟩))
  · intro b; cases b
    · rw [geo.src]; exact operand_read c ctx (.work 5)
    · rw [geo.constants]
      exact fun a h => ctx.read a (c.readLiteral .table a (curve_table_inside c h))
  · intro a h
    obtain ⟨k,m⟩ := curve_literal (base := base) h
    exact ctx.read a (c.readLiteral k a m)
  · have same := BlsFp2Mul.ARM64.readWords_of_cells _ _ (c.validLiteral .curveSquared)
      (fun a held => ctx.keepsLiteral a ⟨.curveSquared, held⟩)
    exact (congrArg Kzg.FrMul.pack same).trans c.constants.curveSquared

#print axioms curveInvocation

#print axioms curve_literal

end Crypto.BlsSimpleSwu.ARM64
