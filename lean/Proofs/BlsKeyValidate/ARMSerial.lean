import Proofs.BlsKeyValidate.ARMAdmission
import Proofs.BlsKeyValidate.ARMPublish
import Proofs.BlsG1Add.ARMInfinityMemory

set_option maxRecDepth 23000
set_option maxHeartbeats 10500000

namespace Crypto.BlsKeyValidate.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.HMACSHA256 (regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append frameMem savedRegister writeWords_word)
open Crypto.BlsG1Uncompress.ARM64 (inputBytes input word_of_same_cells setupEvents)
open Crypto.BlsFp2Inverse.ARM64 (keeps_read keeps_write)

structure Result (s out : State) : Prop where
  status : out.readReg64 .x0 = 0
  value : out.mem.read64 (output s).base = reference (inputBytes s)
  frame : ∀ p, ¬ (stack s).Contains p → ¬ (output s).Contains p → out.mem.cells p = s.mem.cells p
  pc : out.pc = s.readReg64 .lr
  stackRestored : out.sp = s.sp
  live : out.status = .Running
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)

def tailTrace (pc sp dst link : Address) : List InstructionObservation :=
  setupEvents sp pc 2 ++
    [⟨pc + 8#64, pc + 12#64, sp, sp, [⟨true, dst, 8⟩]⟩] ++ returnEvents (pc + 12#64) sp link

def instructionBound : Nat := BlsKeyValidatePoint.ARM64.instructionBound + 23

theorem complete {base : Address} {s t u : State} {events}
    (r : Resources base s) (entry : Launched base s t)
    (run : LinkedExecution (BlsKeyValidatePoint.ARM64.imageAt (pointBase base)) t events u)
    (result : BlsKeyValidatePoint.ARM64.SerialResult t u) :
    ∃ out, LinkedExecution (imageAt base) s
      ((launchTrace base s.sp ++ events) ++ tailTrace (base + 44#64) (s.sp - 240#64)
        (output s).base (s.readReg64 .lr)) out ∧ Result s out := by
  have full := entry.run.append (embed_point run)
  have valid := stack_valid r.stackSpace
  have savedValid := regionSlice_valid _ _ _ valid (by decide : 2784 + 96 ≤ 2880)
  have childStack := entered_stack entry.stack
  have childPoint := entered_output entry.stack entry.point
  have placed := result.stackRestored.trans entry.stack
  have pc := result.pc.trans entry.link
  have dst : u.readReg64 .x20 = (output s).base := (result.saved ⟨3, by decide⟩).trans entry.destination
  have canWrite : u.mem.canWrite (u.readReg64 .x20) 8 = true := by
    rw [dst]
    have h := caller_region_write s.mem (output s) r.outputValid r.outputWrite 0 8 (by decide : 0 + 8 ≤ 8)
    exact keeps_write full _ _ (by simpa using h)
  have published := publish_effect u canWrite
  let flagged := flagState u
  have stable (p : Address) (held : (saved s).Contains p) :
      flagged.mem.cells p = (frameMem s 96#64).cells p := by
    have owned := regionSlice_inside _ _ _ valid (by decide : 2784 + 96 ≤ 2880) p held
    have notOut : ¬ (output s).Contains p := fun hit => r.outputSeparate p hit (.inr owned)
    have notChild : ¬ (BlsKeyValidatePoint.ARM64.stack t).Contains p := by
      rw [childStack]
      exact fun hit => regionSlices_disjoint _ _ _ _ _ valid (by decide : 0 + 2640 ≤ 2784)
        (by decide : 2784 + 96 ≤ 2880) p ⟨hit, held⟩
    have notStage : ¬ (BlsKeyValidatePoint.ARM64.outputPoint t).Contains p := by
      rw [childPoint]
      exact fun hit => regionSlices_disjoint _ _ _ _ _ valid (by decide : 2640 + 144 ≤ 2784)
        (by decide : 2784 + 96 ≤ 2880) p ⟨hit, held⟩
    rw [show flagged.mem = _ from published.memory, dst,
      write64_cells_outside _ _ _ _ (caller_outside_delta _ r.outputValid p notOut),
      result.frame p notChild (.inr notStage), entry.memory]
  have savedWords (i : Fin 12) :
      flagged.mem.read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
        s.readReg64 (savedRegister i.val) := by
    have fits : 8 * i.val + 8 ≤ (saved s).bytes := by
      have bounded := i.isLt
      change 8 * i.val + 8 ≤ 96
      omega
    have word := word_of_same_cells (saved s) savedValid (8 * i.val) fits stable
    rw [saved_address] at word
    rw [word, frameMem]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  have readable (i : Fin 12) :
      flagged.mem.canRead (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [← saved_address]
    apply caller_region_read _ _ savedValid
    · intro p held
      have read := r.stackRead p (regionSlice_inside _ _ _ valid (by decide : 2784 + 96 ≤ 2880) p held)
      rw [show flagged.mem = _ from published.memory]
      apply canRead_write64
      exact keeps_read full _ _ read
    · have bounded := i.isLt
      change 8 * i.val + 8 ≤ 96
      omega
  have flagPlaced : flagged.sp = s.sp - 240#64 := published.stack.trans placed
  have flagLive : flagged.status = .Running := published.live.trans result.live
  have finish := finish_effect 0 s flagged flagPlaced r.parser.alignedStack flagLive readable savedWords
  have shape : ARM64.finish = flagCode ++ returnCode 0 := rfl
  have out : runDecoded ARM64.finish u = returned 0 flagged := by
    rw [shape, run_append]
    rfl
  have finishPath := segment fragments.2.2
    (show u.pc = base + BitVec.ofNat 64 44 from pc) (full.keeps_code r.outerImage)
    (show (runDecoded ARM64.finish u).status = .Running by rw [out]; exact finish.live)
  have trace : decodedEvents ARM64.finish u =
      tailTrace (base + 44#64) (s.sp - 240#64) (output s).base (s.readReg64 .lr) := by
    rw [shape, decodedEvents_append, published.events]
    change _ ++ decodedEvents (returnCode 0) flagged = _
    rw [finish.events, published.pc, published.stack, pc, placed, dst, tailTrace]
  rw [out, trace] at finishPath
  refine ⟨_, full.append finishPath, ⟨finish.value, ?_, ?_, finish.pc, finish.stack, finish.live, finish.saved⟩⟩
  · rw [finish.memory, show flagged.mem = _ from published.memory, dst, BlsG1Add.ARM64.word_store_same,
      result.status, stage_input r entry, of_point_status]
  · intro p outsideStack outsideOut
    have notChild : ¬ (BlsKeyValidatePoint.ARM64.stack t).Contains p :=
      fun h => outsideStack (regionSlice_inside _ _ _ valid (by decide : 0 + 2640 ≤ 2880) p
        (by simpa only [← childStack] using h))
    have notStage : ¬ (BlsKeyValidatePoint.ARM64.outputPoint t).Contains p :=
      fun h => outsideStack (regionSlice_inside _ _ _ valid (by decide : 2640 + 144 ≤ 2880) p
        (show (staged s).Contains p from childPoint ▸ h))
    rw [finish.memory, show flagged.mem = _ from published.memory, dst,
      write64_cells_outside _ _ _ _ (caller_outside_delta _ r.outputValid p outsideOut),
      result.frame p notChild (.inr notStage)]
    exact entry.frame p (fun h => outsideStack
      (regionSlice_inside _ _ _ valid (by decide : 2784 + 96 ≤ 2880) p h))

theorem paired_serial {base : Address} {s t : State}
    (a : Resources base s) (b : Resources base t) (same : BlsKeyValidatePoint.ARM64.SamePublic s t) :
    ∃ u v events, LinkedExecution (imageAt base) s events u ∧
      LinkedExecution (imageAt base) t events v ∧ events.length ≤ instructionBound ∧
      Result s u ∧ Result t v := by
  have left := launch a
  have right := launch b
  have childPublic : BlsKeyValidatePoint.ARM64.SamePublic (launched s) (launched t) := by
    refine ⟨?_, ?_, ?_, left.link.trans right.link.symm, ?_⟩
    · rw [left.stack, right.stack, same.stack]
    · rw [left.input, right.input, same.input]
    · rw [left.point, right.point, left.stack, right.stack, same.stack]
    · exact (stage_input a left).trans (same.bytes.trans (stage_input b right).symm)
  obtain ⟨u, v, events, runA, runB, cost, resultA, resultB⟩ :=
    BlsKeyValidatePoint.ARM64.paired_serial (admit a left) (admit b right) childPublic
  obtain ⟨outA, activeA, finalA⟩ := complete a left runA resultA
  obtain ⟨outB, activeB, finalB⟩ := complete b right runB resultB
  simp only [← same.stack, output, ← same.output, ← same.link] at activeB
  refine ⟨outA, outB, _, activeA, activeB, ?_, finalA, finalB⟩
  simp only [List.length_append]
  have front : (launchTrace base s.sp).length = 11 := rfl
  have back : (tailTrace (base + 44#64) (s.sp - 240#64) (output s).base (s.readReg64 .lr)).length = 12 := rfl
  rw [front, back]
  unfold instructionBound
  omega

end Crypto.BlsKeyValidate.ARM64
