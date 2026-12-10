import Proofs.BlsG1Add.ARMStandardSelectorPath
import Proofs.BlsG1Add.ARMSelectorPrepare
import Proofs.BlsG1Add.ARMSelectorOutput

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 8000000

namespace Crypto.BlsG1Add.Standard.ARM64

open Crypto.BlsG1Add
open Crypto.BlsG1Add.ARM64
open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsG1Double (pointRegion pointValue)
open Crypto.Poly1305.ARM64 (checkStraightLine fragment_replay checkStraightLine_permitted)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)

attribute [local irreducible] selectLoop selectionMemory

private theorem return_site : checkStraightLine selectProgram 464 selectorReturnCode = true := by
  decide +kernel

def selectorOutput (s : State) : State := runDecoded selectorReturnCode (selectLoop s 9)

structure Emitted (initial out : State) : Prop where
  mem : out.mem = selectionMemory initial 18
  sp : out.sp = initial.sp
  ret : out.pc = initial.readReg64 .lr
  status : out.readReg64 .x0 = 0#64
  live : out.status = .Running
  frame : ∀ p, ¬(pointRegion (destination initial)).Contains p → out.mem.cells p = initial.mem.cells p

private theorem selector_exit_status (s : State) : (runDecoded selectorReturnCode s).readReg64 .x0 = 0#64 := by
  let zero := execute (.moveWide .W64 .MOVZ .x0 0#16 0) s
  have keep := decoded_register_frame (fun r => r == 0) [.ret .lr] zero (by decide)
  change (runDecoded [.ret .lr] zero).readReg64 .x0 = _
  rw [keep.regs 0#5 (by decide)]
  simp (config := {decide := true}) [zero,execute,Arm64.execInstWithSvc,Arm64.execMoveWide,
    State.readReg64,State.writeReg64,State.writeReg,State.advancePC,Arm64.RegFile.read,Arm64.RegFile.write]

private theorem selector_return {base : Word} {s : State}
    (here : s.pc = selectorBase base + BitVec.ofNat 64 464)
    (loaded : (Image.selector.program base).CodeLoaded s.mem) (live : s.status = .Running) :
    ∃ trace : List InstructionObservation, FamilyPath base s trace (runDecoded selectorReturnCode s) ∧
      trace = decodedEvents selectorReturnCode s := by
  have endLive : (runDecoded selectorReturnCode s).status = .Running := live
  obtain ⟨trace, ret⟩ := fragment_replay return_site here loaded endLive
  exact ⟨trace, to_family_path (replay_linked (routine := .selector) ret
    (checkStraightLine_permitted return_site)), ret.decoded_events⟩

theorem emit_selector {base : Word} {s : State} (grant : SelectionRights s)
    (loaded : (Image.selector.program base).CodeLoaded s.mem) (live : s.status = .Running)
    (address : s.pc = selectorBase base + 384#64) (counter : s.readReg64 .x12 = 9#64) :
    ∃ (trace tail : List InstructionObservation), FamilyPath base s (trace ++ tail) (selectorOutput s) ∧
      trace = loopTrace s 9 ∧ tail = decodedEvents selectorReturnCode (selectLoop s 9) ∧
      Emitted s (selectorOutput s) := by
  let state := selectLoop s 9
  have walked : FamilyPath base s (loopTrace s 9) state := linked_loop grant address live loaded counter 9 (by decide)
  have calculated : LoopFacts s state 9 := selection_loop s grant counter 9 (by decide)
  have atReturn : state.pc = selectorBase base + BitVec.ofNat 64 464 := by
    rw [calculated.pc, if_pos rfl, address, BitVec.add_assoc]
    rfl
  have stateLive := calculated.live.trans live
  obtain ⟨tail, returned, exactTail⟩ := selector_return atReturn (walked.keeps_code loaded) stateLive
  have finalPath : FamilyPath base s (loopTrace s 9 ++ tail) (selectorOutput s) := walked.append returned
  have effect : Emitted s (selectorOutput s) := by
    refine ⟨calculated.memory, calculated.sp, calculated.ret, ?_, stateLive, ?_⟩
    · exact selector_exit_status state
    intro p notOut
    change state.mem.cells p = _
    rw [calculated.memory]
    unfold selectionMemory
    exact writeWords_outside _ _ _ _ p (caller_outside_delta _ grant.outputValid p notOut)
  exact ⟨loopTrace s 9, tail, finalPath, rfl, exactTail, effect⟩

theorem selector_body_frame (s : State) (rights : PredicateRights s) :
    RegisterFrame (fun i => decide (18 ≤ i)) s (selectorOutput (readyLoop s)) := by
  have loop (t : State) (n : Nat) : RegisterFrame (fun i => decide (18 ≤ i)) t (selectLoop t n) := by
    induction n with
    | zero => rw [selectLoop]; exact .refl _ _
    | succ n ih =>
      rw [selectLoop]
      exact ih.trans (decoded_register_frame _ selectionIteration _ (by decide +kernel))
  have endLoop := loop (readyLoop s) 9
  have exit : RegisterFrame (fun i => decide (18 ≤ i)) (selectLoop (readyLoop s) 9) (selectorOutput (readyLoop s)) :=
    decoded_register_frame _ selectorReturnCode _ (by decide +kernel)
  have pool : RegisterFrame preservedDuringFill (predicates s) (poolEntry s) := pool_frame (predicates s)
  have fill : RegisterFrame preservedDuringFill (poolEntry s) (didFill s) := fill_frame (poolEntry s)
  have setup : RegisterFrame preservedDuringFill (didFill s) (readyLoop s) := setup_frame (didFill s)
  have prepared := (pool.trans fill).trans setup
  have flags := (predicate_facts s rights).keep
  have body := endLoop.trans exit
  refine ⟨?_,body.vectors.trans (prepared.vectors.trans flags.vectors),
    body.fpsr.trans (prepared.fpsr.trans flags.fpsr),body.threadPointer.trans (prepared.threadPointer.trans flags.threadPointer)⟩
  intro r keep
  have high : 18 ≤ r.toNat := of_decide_eq_true keep
  exact ((body.regs r keep).trans (prepared.regs r (by simp [preservedDuringFill,high]))).trans
    (flags.regs r (by simp [high]))

theorem emitted_value {s out : State} (result : Emitted s out)
    (first second : BlsG1Neg.Point) (values : SelectorValues s first second) :
    pointValue out.mem (destination s) = reference first second := by
  rw [result.mem]
  exact select_output s first second values

end Crypto.BlsG1Add.Standard.ARM64
