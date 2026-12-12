import Proofs.BlsKeyValidatePoint.ARMOutput
import Proofs.BlsKeyValidatePoint.ARMSubgroupBridge
import Proofs.BlsKeyValidatePoint.ARMStack

set_option maxRecDepth 16000
set_option maxHeartbeats 6500000

namespace Crypto.BlsKeyValidatePoint.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsG1Add.ARM64 (boolWord)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (decodedEvents_length read64_eq_of_cells savedRegister)
open Crypto.BlsFp2Inverse.ARM64 (keeps_read keeps_write)

structure SubgroupExit (initial s : State) (accepted : Bool) : Prop where
  memory : s.mem.read64 (s.sp + 144#64) = boolWord accepted
  destination : s.readReg64 .x20 = (outputPoint initial).base
  stack : s.sp = initial.sp - 256#64
  stackAligned : initial.spAligned = true
  stackValid : (ARM64.stack initial).Valid
  outputValid : (outputPoint initial).Valid
  separated : (outputPoint initial).Disjoint (ARM64.stack initial)
  readStack : ∀ p, (ARM64.stack initial).Contains p → s.mem.canRead p 1 = true
  writeOutput : ∀ p, (outputPoint initial).Contains p → s.mem.canWrite p 1 = true
  saved : ∀ i : Fin 12, s.mem.read64 (initial.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
    initial.readReg64 (savedRegister i.val)

structure DecodeReturn (origin before out : State) (accepted : Bool) : Prop where
  value : out.readReg64 .x0 = if accepted then 0#64 else 5#64
  pc : out.pc = origin.readReg64 .lr
  stack : out.sp = origin.sp
  live : out.status = .Running
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = origin.readReg64 (savedRegister i.val)
  point : accepted = true → BlsG1Double.readPoint out.mem (outputPoint origin).base =
    BlsG1Double.readPoint before.mem before.sp
  outside : ∀ p, accepted = false ∨ ¬ (outputPoint origin).Contains p →
    out.mem.cells p = before.mem.cells p

private theorem saved_reads {initial s out : State} {base : Address} {events} {accepted}
    (res : SubgroupExit initial s accepted)
    (run : LinkedExecution (imageAt base) s events out) (i : Fin 12) :
    out.mem.canRead (initial.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  rw [← saved_address]
  apply caller_region_read _ _ (regionSlice_valid _ _ _ res.stackValid (by change 2544 + 96 ≤ 2640; decide))
  · intro p held
    exact keeps_read run _ _ (res.readStack p
      (regionSlice_inside _ _ _ res.stackValid (by change 2544 + 96 ≤ 2640; decide) p held))
  · have hi := i.isLt
    change 8 * i.val + 8 ≤ 96
    omega

def subgroupFinishTrace (base : Address) (s : State) (destination link : Address) (accepted : Bool) :
    List InstructionObservation :=
  ([⟨base + 116#64, base + 120#64, s.sp, s.sp, [⟨false, s.sp + 144#64, 8⟩]⟩] ++
    [⟨base + 120#64, base + subgroupNext accepted, s.sp, s.sp, []⟩]) ++
    (if accepted then BlsG1Uncompress.ARM64.pointCopyEvents (base + 124#64) s.sp destination else []) ++
    returnEvents (base + (if accepted then 204#64 else 240#64)) s.sp link

theorem finish_subgroup {base : Address} {initial s : State} {accepted : Bool}
    (res : SubgroupExit initial s accepted)
    (pc : s.pc = base + 116#64) (live : s.status = .Running)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) :
    ∃ out, LinkedExecution (imageAt base) s
      (subgroupFinishTrace base s (outputPoint initial).base (initial.readReg64 .lr) accepted) out ∧
      (subgroupFinishTrace base s (outputPoint initial).base (initial.readReg64 .lr) accepted).length ≤ 31 ∧
      DecodeReturn initial s out accepted := by
  have aligned : s.spAligned = true := by
    change ((s.sp &&& 15#64) == 0#64) = true
    rw [res.stack, BlsG1Double.ARM64.aligned_sub _ _ (beq_iff_eq.mp res.stackAligned) (by decide)]
    rfl
  have flagValid := regionSlice_valid _ _ _ res.stackValid (by change 2528 + 8 ≤ 2640; decide)
  have flagAddr : (flagSlot initial).base = s.sp + 144#64 := by
    unfold flagSlot stack Crypto.HMACSHA256.regionSlice
    rw [res.stack]
    bv_omega
  have flagRead : s.mem.canRead (s.sp + 144#64) 8 = true := by
    rw [← flagAddr]
    have readable := caller_region_read s.mem (flagSlot initial) flagValid
      (fun p held => res.readStack p (regionSlice_inside _ _ _ res.stackValid
        (by change 2528 + 8 ≤ 2640; decide) p held)) 0 8 (by change 8 ≤ 8; decide)
    simpa using readable
  let seen := runDecoded predicateLoad s
  have facts := predicate_effect s aligned flagRead
  have load := segment fragments.2.2.2.2.2.1 pc loaded (facts.live.trans live)
  have atBranch : seen.pc = base + 120#64 := by rw [show seen.pc = s.pc + 4#64 from facts.pc, pc]; bv_omega
  have choose : (seen.readReg64 .x9 != 0#64) = accepted := by
    rw [show seen.readReg64 .x9 = s.mem.read64 (s.sp + 144#64) from facts.flag, res.memory]
    cases accepted <;> rfl
  have route := subgroup_branch atBranch (facts.live.trans live) (load.keeps_code loaded)
  simp only [choose] at route
  let next := seen.setPC (base + subgroupNext accepted)
  have flagEvent : Crypto.HMACSHA256.ARM64.decodedEvents predicateLoad s =
      [⟨base + 116#64, base + 120#64, s.sp, s.sp, [⟨false, s.sp + 144#64, 8⟩]⟩] := by
    change ([⟨s.pc, seen.pc, s.sp, seen.sp, [⟨false, s.sp + 144#64, 8⟩]⟩] : List InstructionObservation) = _
    rw [pc, atBranch, facts.stack]
  have intoNext := load.append route
  rw [flagEvent, atBranch, facts.stack] at intoNext
  have nextStack : next.sp = initial.sp - 256#64 := facts.stack.trans res.stack
  have nextMem : next.mem = s.mem := facts.memory
  have nextLive : next.status = .Running := facts.live.trans live
  have nextOutput : next.readReg64 .x20 = (outputPoint initial).base := facts.output.trans res.destination
  cases accepted
  · have effect := finish_effect 5 initial next nextStack res.stackAligned nextLive
      (saved_reads res intoNext) (fun i => by rw [nextMem]; exact res.saved i)
    have finishPath := segment fragments.2.2.2.2.2.2.2.2.2
      (show next.pc = base + BitVec.ofNat 64 240 from rfl) (intoNext.keeps_code loaded) effect.live
    have returning := intoNext.append finishPath
    rw [effect.events, show next.pc = base + 240#64 from rfl, show next.sp = s.sp from facts.stack] at returning
    refine ⟨_, ?_, ?_,
      ⟨effect.value, effect.pc, effect.stack, effect.live, effect.saved, (fun h => Bool.noConfusion h), ?_⟩⟩
    · simpa only [subgroupFinishTrace, subgroupNext, Bool.false_eq_true, if_false, List.append_nil] using returning
    · change 11 ≤ 31
      decide
    · intro p _
      change (returned 5 next).mem.cells p = _
      rw [effect.memory, nextMem]
  · obtain ⟨copied, copyPath, stored⟩ := copy_output
      ⟨nextStack, nextOutput, res.stackValid, res.outputValid, res.separated,
        (fun p held => by rw [nextMem]; exact res.readStack p held),
        (fun p held => by rw [nextMem]; exact res.writeOutput p held)⟩
      (show next.pc = base + 124#64 from rfl) nextLive (intoNext.keeps_code loaded)
    have throughCopy := intoNext.append copyPath
    have saved (i : Fin 12) :
        copied.mem.read64 (initial.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
          initial.readReg64 (savedRegister i.val) := by
      rw [← res.saved i, ← nextMem, ← saved_address]
      apply read64_eq_of_cells
      intro j
      apply stored.outside
      intro hit
      apply res.separated _ ⟨hit, ?_⟩
      apply regionSlice_inside _ _ _ res.stackValid (by change 2544 + 96 ≤ 2640; decide)
      have valid := regionSlice_valid _ _ _ res.stackValid (by change 2544 + 96 ≤ 2640; decide)
      have bound : 8 * i.val + j.val < (savedSlot initial).bytes := by
        have hi := i.isLt
        have hj := j.isLt
        change 8 * i.val + j.val < 96
        omega
      have member := caller_region_contains_offset _ valid _ bound
      simpa only [BitVec.add_assoc, BitVec.ofNat_add] using member
    have effect := finish_effect 0 initial copied (stored.stack.trans nextStack) res.stackAligned stored.live
      (saved_reads res throughCopy) saved
    have finishPC : copied.pc = base + BitVec.ofNat 64 204 := by
      rw [stored.pc, show next.pc = base + 124#64 from rfl]
      bv_omega
    have finishPath := segment fragments.2.2.2.2.2.2.2.2.1 finishPC
      (throughCopy.keeps_code loaded) effect.live
    have returning := throughCopy.append finishPath
    rw [effect.events, finishPC, stored.stack, show next.pc = base + 124#64 from rfl,
      show next.sp = s.sp from facts.stack] at returning
    refine ⟨_, ?_, ?_, ⟨effect.value, effect.pc, effect.stack, effect.live, effect.saved, ?_, ?_⟩⟩
    · simpa only [subgroupFinishTrace, subgroupNext, if_true] using returning
    · change 31 ≤ 31
      decide
    · intro _
      change BlsG1Double.readPoint (returned 0 copied).mem _ = _
      rw [effect.memory, stored.output, nextMem, show next.sp = s.sp from facts.stack]
    · intro p away
      change (returned 0 copied).mem.cells p = _
      rw [effect.memory, stored.outside p (away.resolve_left (by decide)), nextMem]

end Crypto.BlsKeyValidatePoint.ARM64
