import Proofs.BlsG2Decode.ARMParserResult
import Proofs.BlsG2Decode.ARMControl
import Proofs.BlsG2Decode.ARMReturn
import Proofs.BlsG2Decode.ARMOutput

set_option maxRecDepth 16000
set_option maxHeartbeats 5500000

namespace Crypto.BlsG2Decode.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsG2Uncompress.ARM64 (inputBytes word_of_same_cells)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (decodedEvents_length frameMem savedRegister writeWords_word)
open Crypto.BlsFp2Inverse.ARM64 (keeps_read)

structure Rejected (s out : State) : Prop where
  status : out.readReg64 .x0 = 10#64
  returned : out.pc = s.readReg64 .lr
  stack : out.sp = s.sp
  live : out.status = .Running
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  platform : BlsG2MulNegX.ARM64.Platform s out
  frame : ∀ p, ¬ (ARM64.stack s).Contains p → out.mem.cells p = s.mem.cells p

def parserRejectTrace (base : Address) (s : State) (events : List InstructionObservation) :=
  ((parserPrefix base s.sp ++ events) ++
    [⟨base + 48#64, base + 260#64, s.sp - 400#64, s.sp - 400#64, []⟩]) ++
    returnEvents (base + 260#64) (s.sp - 400#64) (s.readReg64 .lr)

theorem parser_reject {base : Address} {s u : State} {entry : State} {events}
    (res : ParserResources base s)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem)
    (started : ParserStarted base s entry)
    (path : LinkedExecution (imageAt base) entry events u)
    (finished : ParserFinished s entry u (base + 48#64))
    (invalid : BlsG2Uncompress.reference (inputBytes s) = none) :
    ∃ out, LinkedExecution (imageAt base) s (parserRejectTrace base s events) out ∧
      (parserRejectTrace base s events).length = events.length + 22 ∧ Rejected s out := by
  have valid := stack_valid res.stackAvailable
  have status : u.readReg64 .x0 = 10#64 := by
    rw [finished.status, BlsG2Uncompress.status, invalid]
    rfl
  let close := u.setPC (base + 260#64)
  have code := (started.path.append path).keeps_code loaded
  have route : LinkedExecution (imageAt base) u
      [⟨u.pc, close.pc, u.sp, u.sp, []⟩] close := by
    simpa only [status, parserNext, show (10#64 != 0#64) = true from rfl, if_true] using
      parser_branch finished.returned finished.live code
  have intoClose := (started.path.append path).append route
  have placed := finished.stack.trans started.stack
  have work := parser_stack started.stack
  have point := parser_output started.stack started.result
  have savedValid := regionSlice_valid _ _ _ valid (by change 3792 + 96 ≤ 3888; decide)
  have stable (p : Address) (held : (savedSlot s).Contains p) :
      close.mem.cells p = (frameMem s 96#64).cells p := by
    change u.mem.cells p = _
    rw [finished.frame p, started.memory]
    · rw [work]
      intro hit
      exact regionSlices_disjoint _ _ _ _ _ valid (by decide : 1664 + 1824 ≤ 3792)
        (by change 3792 + 96 ≤ 3888; decide) p ⟨hit, held⟩
    · rw [point]
      intro hit
      exact regionSlices_disjoint _ _ _ _ _ valid (by decide : 3488 + 288 ≤ 3792)
        (by change 3792 + 96 ≤ 3888; decide) p ⟨hit, held⟩
  have read (i : Fin 12) :
      close.mem.canRead (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [← saved_address]
    apply caller_region_read _ _ savedValid
    · intro p inside
      exact keeps_read intoClose _ _ (res.stackRead p
        (regionSlice_inside _ _ _ valid (by change 3792 + 96 ≤ 3888; decide) p inside))
    · have bound := i.isLt
      change 8 * i.val + 8 ≤ 96
      omega
  have saved (i : Fin 12) :
      close.mem.read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
        s.readReg64 (savedRegister i.val) := by
    have bound : 8 * i.val + 8 ≤ (savedSlot s).bytes := by
      have hi := i.isLt
      change 8 * i.val + 8 ≤ 96
      omega
    have word := word_of_same_cells (savedSlot s) savedValid (8 * i.val) bound stable
    rw [saved_address] at word
    rw [word, frameMem]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  have result := finish_effect 10 s close placed res.alignedStack finished.live read saved
  have done := segment fragments.2.2.2.2.2.2.2.2.2 (show close.pc = base + BitVec.ofNat 64 260 from rfl)
    (intoClose.keeps_code loaded) result.live
  have closed := intoClose.append done
  have closePC : close.pc = base + 260#64 := rfl
  have closeSP : close.sp = s.sp - 400#64 := placed
  have replay : LinkedExecution (imageAt base) s (parserRejectTrace base s events) (returned 10 close) := by
    rw [result.events, finished.returned, closePC, closeSP, placed] at closed
    exact closed
  refine ⟨_, replay, ?_, ⟨result.value, result.pc, result.stack, result.live, result.saved,
    finished.platform.trans ((pc_platform u _).trans (return_error_platform close)), ?_⟩⟩
  · simp only [parserRejectTrace, List.length_append, List.length_cons, List.length_nil]
    have beginCount : (parserPrefix base s.sp).length = 12 := rfl
    have finishCount : (returnEvents (base + 260#64) (s.sp - 400#64) (s.readReg64 .lr)).length = 9 := rfl
    rw [beginCount, finishCount]
    omega
  change ∀ p, ¬ (stack s).Contains p → (returned 10 close).mem.cells p = s.mem.cells p
  intro p away
  have mem : (returned 10 close).mem.cells p = u.mem.cells p := congrArg (fun m : Arm64.Memory => m.cells p) result.memory
  rw [mem, finished.frame p]
  · exact started.frame p (fun held => away
      (regionSlice_inside _ _ _ valid (by change 3792 + 96 ≤ 3888; decide) p held))
  · rw [work]
    exact fun held => away (regionSlice_inside _ _ _ valid (by change 1664 + 1824 ≤ 3888; decide) p held)
  · rw [point]
    exact fun held => away (regionSlice_inside _ _ _ valid (by change 3488 + 288 ≤ 3888; decide) p held)

theorem paired_parser_reject {base : Address} {s t : State}
    (a : ParserResources base s) (b : ParserResources base t)
    (pcA : s.pc = base) (pcB : t.pc = base)
    (liveA : s.status = .Running) (liveB : t.status = .Running)
    (codeA : (imageAt base .wrapper).CodeLoaded s.mem)
    (codeB : (imageAt base .wrapper).CodeLoaded t.mem)
    (stack : s.sp = t.sp) (input : s.readReg64 .x0 = t.readReg64 .x0)
    (link : s.readReg64 .lr = t.readReg64 .lr) (encoding : inputBytes s = inputBytes t)
    (invalid : BlsG2Uncompress.reference (inputBytes s) = none) :
    ∃ outA outB trace, LinkedExecution (imageAt base) s trace outA ∧
      LinkedExecution (imageAt base) t trace outB ∧ trace.length ≤ BlsG2Uncompress.ARM64.pairedBound + 22 ∧
      Rejected s outA ∧ Rejected t outB := by
  have beganA := parser_admitted a pcA liveA codeA
  have beganB := parser_admitted b pcB liveB codeB
  obtain ⟨_, _, events, bound, parsedA, parsedB, resultA, resultB⟩ :=
    paired_parser (entryA := parserEntry a pcA liveA codeA) (entryB := parserEntry b pcB liveB codeB)
      beganA beganB stack input encoding
  obtain ⟨outA, runA, count, rejectedA⟩ := parser_reject a codeA beganA parsedA resultA invalid
  obtain ⟨outB, runB, _, rejectedB⟩ := parser_reject b codeB beganB parsedB resultB (encoding ▸ invalid)
  have same : parserRejectTrace base s events = parserRejectTrace base t events := by
    simp only [parserRejectTrace, stack, link]
  exact ⟨outA, outB, _, runA, same.symm ▸ runB, by omega, rejectedA, rejectedB⟩

theorem reject_preserves_output {s t : State} (result : Rejected s t)
    (apart : (outputPoint s).Disjoint (stack s)) {p : Address} (held : (outputPoint s).Contains p) :
    t.mem.cells p = s.mem.cells p :=
  result.frame p (fun onStack => apart p ⟨held, onStack⟩)

#print axioms parser_reject
#print axioms paired_parser_reject
#print axioms reject_preserves_output

end Crypto.BlsG2Decode.ARM64
