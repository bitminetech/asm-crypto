import Proofs.BlsG2Decode.ARMReject
import Proofs.BlsG2Decode.ARMSubgroupResult
import Proofs.BlsG2Decode.ARMSubgroupAdmission
import Proofs.BlsG2Decode.PointFrame
import Proofs.BlsG2Decode.ARMFinishSubgroup

set_option maxRecDepth 16500
set_option maxHeartbeats 6500000

namespace Crypto.BlsG2Decode.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsG2Uncompress.ARM64 (inputBytes word_of_same_cells words_of_same_cells)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister writeWords_word)
open Crypto.BlsFp2Inverse.ARM64 (keeps_read keeps_write)
open Crypto.BlsG2InSubgroup (test)

structure SubgroupLaunched (base : Address) (origin entered : State)
    (events : List InstructionObservation) : Prop where
  path : LinkedExecution (imageAt base) origin events entered
  position : entered.sp = origin.sp - 400#64
  argument : entered.readReg64 .x0 = entered.sp
  result : entered.readReg64 .x1 = entered.sp + 288#64
  output : entered.readReg64 .x20 = (outputPoint origin).base
  link : entered.readReg64 .lr = base + 64#64
  frame : ∀ p, ¬ (stack origin).Contains p → entered.mem.cells p = origin.mem.cells p
  saved : ∀ p, (savedSlot origin).Contains p → entered.mem.cells p = (frameMem origin 96#64).cells p

theorem SubgroupLaunched.placed {base s t events} (began : SubgroupLaunched base s t events) :
    Placed s t := ⟨began.position, began.argument, began.result⟩

private theorem subgroup_outside {base : Address} {s u entry : State}
    {events} (began : SubgroupLaunched base s entry events) (done : SubgroupFinished entry u)
    (valid : (stack s).Valid) :
    ∀ p, ¬ (stack s).Contains p → u.mem.cells p = s.mem.cells p := by
  intro p away
  refine (done.frame p ?_ ?_).trans (began.frame p away)
  · rw [subgroup_flag began.placed]
    exact fun h => away (regionSlice_inside _ _ _ valid (by change 3776 + 8 ≤ 3888; decide) p h)
  · change ¬ (predicateStack entry).Contains p
    rw [subgroup_stack began.placed]
    exact fun h => away (regionSlice_inside _ _ _ valid (by change 3488 ≤ 3888; decide) p h)

private theorem subgroup_saved {base : Address} {s u entry : State}
    {events} (began : SubgroupLaunched base s entry events) (done : SubgroupFinished entry u)
    (valid : (stack s).Valid) :
    ∀ i : Fin 12, u.mem.read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
      s.readReg64 (savedRegister i.val) := by
  have savedBytes (p : Address) (held : (savedSlot s).Contains p) :
      u.mem.cells p = (frameMem s 96#64).cells p := by
    refine (done.frame p ?_ ?_).trans (began.saved p held)
    · rw [subgroup_flag began.placed]
      intro hit
      exact regionSlices_disjoint _ _ _ _ _ valid (by decide : 3776 + 8 ≤ 3792)
        (by change 3792 + 96 ≤ 3888; decide) p ⟨hit, held⟩
    · change ¬ (predicateStack entry).Contains p
      rw [subgroup_stack began.placed]
      intro hit
      exact regionSlices_disjoint _ _ _ _ _ valid (by decide : 0 + 3488 ≤ 3792)
        (by change 3792 + 96 ≤ 3888; decide) p ⟨hit, held⟩
  intro i
  have bound : 8 * i.val + 8 ≤ (savedSlot s).bytes := by
    have hi := i.isLt
    change 8 * i.val + 8 ≤ 96
    omega
  have area : (savedSlot s).Valid := regionSlice_valid _ _ _ valid (by change 3792 + 96 ≤ 3888; decide)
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
    let accept := test (BlsG2Double.decode (BlsG2Double.readPoint entry.mem (entry.readReg64 .x0)))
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
    BlsG2Double.readPoint u.mem u.sp = BlsG2Double.readPoint entry.mem (entry.readReg64 .x0) := by
  rw [done.stack, ← began.argument]
  have input := subgroup_point began.placed
  have area : (BlsG2InSubgroup.ARM64.slot entry .input).Valid := by
    rw [input]
    exact Core.arm.slot_valid s.sp valid .point
  obtain ⟨_, stackPoint, pointFlag⟩ := subgroup_disjoint began.placed valid
  exact point_frame area (fun p held => done.frame p
    (fun hit => pointFlag p ⟨held,hit⟩) (fun hit => stackPoint p ⟨hit,held⟩))

#print axioms SubgroupLaunched.placed
#print axioms subgroup_after
#print axioms subgroup_keeps_point

end Crypto.BlsG2Decode.ARM64
