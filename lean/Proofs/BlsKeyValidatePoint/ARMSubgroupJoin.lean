import Proofs.BlsKeyValidatePoint.ARMReject
import Proofs.BlsKeyValidatePoint.ARMSubgroupStack
import Proofs.BlsKeyValidatePoint.ARMFinishSubgroup

set_option maxRecDepth 16500
set_option maxHeartbeats 6500000

namespace Crypto.BlsKeyValidatePoint.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsG1Uncompress.ARM64 (inputBytes word_of_same_cells words_of_same_cells)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister writeWords_word)
open Crypto.BlsFp2Inverse.ARM64 (keeps_read keeps_write)
open Crypto.BlsG1Add.ARM64 (boolWord)

structure SubgroupLaunched (base : Address) (origin entered : State)
    (events : List InstructionObservation) : Prop where
  path : LinkedExecution (imageAt base) origin events entered
  position : entered.sp = origin.sp - 256#64
  argument : entered.readReg64 .x0 = entered.sp
  result : entered.readReg64 .x1 = entered.sp + 144#64
  output : entered.readReg64 .x20 = (outputPoint origin).base
  link : entered.readReg64 .lr = base + 116#64
  frame : ∀ p, ¬ (stack origin).Contains p → entered.mem.cells p = origin.mem.cells p
  saved : ∀ p, (savedSlot origin).Contains p → entered.mem.cells p = (frameMem origin 96#64).cells p

private theorem subgroup_outside {base : Address} {s u entry : State}
    {events} (began : SubgroupLaunched base s entry events) (done : SubgroupFinished entry u)
    (valid : (stack s).Valid) :
    ∀ p, ¬ (stack s).Contains p → u.mem.cells p = s.mem.cells p := by
  intro p away
  refine (done.frame p ?_ ?_).trans (began.frame p away)
  · rw [subgroup_flag began.position began.result]
    exact fun h => away (regionSlice_inside _ _ _ valid (by change 2528 + 8 ≤ 2640; decide) p h)
  · rw [subgroup_stack began.position]
    exact fun h => away (regionSlice_inside _ _ _ valid (by change 2384 ≤ 2640; decide) p h)

private theorem subgroup_saved {base : Address} {s u entry : State}
    {events} (began : SubgroupLaunched base s entry events) (done : SubgroupFinished entry u)
    (valid : (stack s).Valid) :
    ∀ i : Fin 12, u.mem.read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
      s.readReg64 (savedRegister i.val) := by
  have savedBytes (p : Address) (held : (savedSlot s).Contains p) :
      u.mem.cells p = (frameMem s 96#64).cells p := by
    refine (done.frame p ?_ ?_).trans (began.saved p held)
    · rw [subgroup_flag began.position began.result]
      intro hit
      exact regionSlices_disjoint _ _ _ _ _ valid (by decide : 2528 + 8 ≤ 2544)
        (by change 2544 + 96 ≤ 2640; decide) p ⟨hit, held⟩
    · rw [subgroup_stack began.position]
      intro hit
      exact regionSlices_disjoint _ _ _ _ _ valid (by decide : 0 + 2384 ≤ 2544)
        (by change 2544 + 96 ≤ 2640; decide) p ⟨hit, held⟩
  intro i
  have bound : 8 * i.val + 8 ≤ (savedSlot s).bytes := by
    have hi := i.isLt
    change 8 * i.val + 8 ≤ 96
    omega
  have area : (savedSlot s).Valid := regionSlice_valid _ _ _ valid (by change 2544 + 96 ≤ 2640; decide)
  have word := word_of_same_cells (savedSlot s) area (8 * i.val) bound savedBytes
  rw [saved_address] at word
  rw [word, frameMem]
  exact writeWords_word _ _ _ _ _ i.isLt (by decide)

theorem subgroup_after {base : Address} {s u entry : State} {beforeEvents trace}
    (began : SubgroupLaunched base s entry beforeEvents)
    (run : LinkedExecution (imageAt base) entry trace u)
    (done : SubgroupFinished entry u)
    (res : ParserResources base s) (outValid : (outputPoint s).Valid)
    (outputApart : (outputPoint s).Disjoint (stack s))
    (writable : ∀ p, (outputPoint s).Contains p → s.mem.canWrite p 1 = true) :
    let accept := BlsG1InSubgroup.reference (BlsG1Double.readPoint entry.mem (entry.readReg64 .x0))
    SubgroupExit s u accept ∧ (∀ p, ¬ (stack s).Contains p → u.mem.cells p = s.mem.cells p) := by
  have path := began.path.append run
  have valid := stack_valid res.stackAvailable
  have outPreserved := done.saved ⟨3, by decide⟩
  have savedX20 : savedRegister 3 = Arm64.Reg.x20 := rfl
  rw [savedX20] at outPreserved
  refine ⟨⟨?_, outPreserved.trans began.output, done.stack.trans began.position,
    res.alignedStack, valid, outValid, outputApart, ?_, ?_, subgroup_saved began done valid⟩,
    subgroup_outside began done valid⟩
  · rw [done.stack, ← began.result]
    exact done.reply
  · exact fun p held => keeps_read path _ _ (res.stackRead p held)
  · exact fun p held => keeps_write path _ _ (writable p held)

theorem subgroup_keeps_point {base : Address} {s u entry : State}
    {events} (began : SubgroupLaunched base s entry events) (done : SubgroupFinished entry u)
    (valid : (stack s).Valid) :
    BlsG1Double.readPoint u.mem u.sp = BlsG1Double.readPoint entry.mem (entry.readReg64 .x0) := by
  rw [done.stack, began.argument]
  let area := BlsG1Double.pointRegion entry.sp
  have areaEq : area = pointSlot s :=
    (congrArg BlsG1Double.pointRegion began.argument).symm.trans
      (subgroup_point began.position began.argument)
  have areaValid : area.Valid := areaEq.symm ▸
    regionSlice_valid _ _ _ valid (by change 2384 + 144 ≤ 2640; decide)
  obtain ⟨childApart, _, flagApart⟩ := subgroup_disjoint valid began.position began.argument began.result
  have same p (held : area.Contains p) : u.mem.cells p = entry.mem.cells p := by
    have inPoint : (BlsG1InSubgroup.ARM64.originalPoint entry).Contains p := by
      change (BlsG1Double.pointRegion (entry.readReg64 .x0)).Contains p
      rw [began.argument]
      exact held
    exact done.frame p (fun hit => flagApart p ⟨inPoint, hit⟩)
      (fun hit => childApart p ⟨hit, inPoint⟩)
  have words (offset : Nat) (fits : offset + 48 ≤ 144) :
      BlsFpNeg.ARM64.readWords u.mem (entry.sp + BitVec.ofNat 64 offset) =
        BlsFpNeg.ARM64.readWords entry.mem (entry.sp + BitVec.ofNat 64 offset) :=
    words_of_same_cells (regionSlice area offset 48) (regionSlice_valid _ _ _ areaValid fits)
      (by exact Nat.le_refl _) (fun p held => same p (regionSlice_inside _ _ _ areaValid fits p held))
  have first := words 0 (by decide)
  simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at first
  simp only [BlsG1Double.readPoint, first, words 48 (by decide), words 96 (by decide)]

end Crypto.BlsKeyValidatePoint.ARM64
