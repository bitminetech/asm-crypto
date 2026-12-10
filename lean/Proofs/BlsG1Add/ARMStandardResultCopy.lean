import Proofs.BlsG1Add.ARMStandardSelectorComplete
import Proofs.BlsFp12Conjugate.ARMCopy
import Proofs.BlsG1Neg.ARM64CopyTrace

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG1Add.Standard.ARM64

open Crypto.BlsG1Add
open Crypto.BlsG1Add.ARM64
open Arm64 (State)
open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay fragment_replay checkStraightLine_permitted addImm run_append)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append writeWords writeWords_canRead writeWords_canWrite writeWords_outside)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords source_word)
open Crypto.BlsFp12Conjugate.ARM64 (Copied pairTarget pairSource copyPair copy_pair)
open Crypto.BlsG1Double (pointRegion pointValue chosen_point)
open Crypto.BlsG1Neg.ARM64 (WordGrants pairCode pairEventsSeries series_events)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)

set_option maxRecDepth 10000 in
private theorem copy_prefix (s : Arm64.State)
    (d : (copiedRegion (pairTarget s) 18).Valid) (r : (copiedRegion (pairSource s) 18).Valid)
    (shares : pairTarget s = pairSource s ∨
      (copiedRegion (pairTarget s) 18).Disjoint (copiedRegion (pairSource s) 18))
    (readable : ∀ i : Fin 18, s.mem.canRead (pairSource s + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (writable : ∀ i : Fin 18, s.mem.canWrite (pairTarget s + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (n : Nat) (fits : n ≤ 9) :
    Copied s (runDecoded (List.replicate n copyPair).flatten s) n := by
  induction n with
  | zero => exact ⟨rfl, by simp [runDecoded], by simp [runDecoded], by simp [runDecoded], rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    let mid := runDecoded (List.replicate n copyPair).flatten s
    have old := ih (by omega)
    have lo : 8 * (2 * n) = 16 * n := by omega
    have hi : 8 * (2 * n + 1) = 16 * n + 8 := by omega
    have fitLow : 2 * n < 18 := by omega
    have fitHigh : 2 * n + 1 < 18 := by omega
    have rl : mid.mem.canRead (pairSource mid) 8 = true := by
      rw [old.memory, old.source, ← lo]
      exact writeWords_canRead _ _ _ _ _ _ (readable ⟨2 * n, fitLow⟩)
    have rh : mid.mem.canRead (pairSource mid + 8#64) 8 = true := by
      rw [old.memory, old.source, BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl,
        ← BitVec.ofNat_add, ← hi]
      exact writeWords_canRead _ _ _ _ _ _ (readable ⟨2 * n + 1, fitHigh⟩)
    have wl : mid.mem.canWrite (pairTarget mid) 8 = true := by
      rw [old.memory, old.target, ← lo, copyWords, writeWords_canWrite]
      exact writable ⟨2 * n, fitLow⟩
    have wh : mid.mem.canWrite (pairTarget mid + 8#64) 8 = true := by
      rw [old.memory, old.target, BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl,
        ← BitVec.ofNat_add, ← hi, copyWords, writeWords_canWrite]
      exact writable ⟨2 * n + 1, fitHigh⟩
    obtain ⟨memory, src, dst, pc, live, stack, dstSaved, srcSaved⟩ := copy_pair mid rl rh wl wh
    simp only [List.replicate_succ', List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_nil, run_append]
    refine ⟨?_, ?_, ?_, ?_, live.trans old.live, stack.trans old.stack,
      dstSaved.trans old.dstSaved, srcSaved.trans old.srcSaved⟩
    · rw [memory, old.memory, old.source, old.target, ← lo]
      have low := source_word s.mem (pairTarget s) (pairSource s) (2 * n) (2 * n) 18 d r shares
        (Nat.le_refl _) fitLow
      have high := source_word s.mem (pairTarget s) (pairSource s) (2 * n) (2 * n + 1) 18 d r shares
        (by omega) fitHigh
      rw [← lo] at hi
      rw [hi, BitVec.ofNat_add, ← BitVec.add_assoc] at high
      rw [low, high]
      have width : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      simp only [copyWords, writeWords]
      have address (a : Word) : a + BitVec.ofNat 64 (8 * (2 * n + 1)) =
          a + BitVec.ofNat 64 (8 * (2 * n)) + 8#64 := by
        rw [hi, BitVec.ofNat_add, ← BitVec.add_assoc]
      rw [← address (pairTarget s), ← address (pairSource s)]
      rfl
    · rw [pc, old.pc, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [src, old.source, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [dst, old.target, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]

def resultCopySetup : List Arm64.Instr := [addImm .x11 .sp 576#12,addImm .x12 .x21 0#12]

def resultCopyStart (s : State) := runDecoded resultCopySetup s

def resultCopied (s : State) := runDecoded selectorResultCopy s

structure ResultCopySetup (s t : State) : Prop where
  source : pairSource t = s.sp+576#64
  target : pairTarget t = s.readReg64 .x21
  memory : t.mem = s.mem
  pc : t.pc = s.pc+8#64
  stack : t.sp = s.sp
  live : t.status = s.status

theorem result_copy_setup (s : State) : ResultCopySetup s (resultCopyStart s) := by
  constructor <;> simp (config := {decide := true}) [resultCopyStart,resultCopySetup,
    pairSource,pairTarget,runDecoded,addImm,Arm64.execInstWithSvc,Arm64.execAddSubImm,Arm64.evalAddSub,
    State.writeReg,State.writeReg64,State.readReg,State.readReg64,State.advancePC,Arm64.RegFile.read,
    Arm64.RegFile.write,BitVec.add_assoc,addWithCarry64_add]

structure ResultCopyReady {base : Word} (c : Invocation base) (s : State) : Prop where
  pc : s.pc = base+536#64
  stack : s.sp = (layout c.cpu).work
  output : s.readReg64 .x21 = (layout c.cpu).destination
  live : s.status = .Running
  code : (Image.wrapper.program base).CodeLoaded s.mem
  readable : ∀ i : Fin 18, s.mem.canRead ((layout c.cpu).work+576#64+BitVec.ofNat 64 (8*(i.val : Nat))) 8 = true
  writable : ∀ i : Fin 18, s.mem.canWrite ((layout c.cpu).destination+BitVec.ofNat 64 (8*(i.val : Nat))) 8 = true

structure ResultCopyDone {base : Word} (c : Invocation base) (s t : State) : Prop where
  pc : t.pc = base+616#64
  stack : t.sp = s.sp
  live : t.status = .Running
  point : pointValue t.mem (layout c.cpu).destination = pointValue s.mem ((layout c.cpu).work+576#64)
  frame : ∀ p, ¬(pointRegion (layout c.cpu).destination).Contains p → t.mem.cells p = s.mem.cells p

private theorem copy_code : selectorResultCopy = resultCopySetup ++ pairCode 9 := by decide +kernel

private theorem result_grants {base : Word} {c : Invocation base} {s : State} (ready : ResultCopyReady c s) :
    WordGrants (resultCopyStart s).mem (pairSource (resultCopyStart s)) (pairTarget (resultCopyStart s)) 18 := by
  have a := result_copy_setup s
  intro i hi
  rw [a.memory,a.source,a.target,ready.stack,ready.output]
  exact ⟨ready.readable ⟨i,hi⟩,ready.writable ⟨i,hi⟩⟩

theorem copy_result_path {base : Word} (c : Invocation base) {s : State} (ready : ResultCopyReady c s) :
    ∃ events, Replay (Image.wrapper.program base) s selectorResultCopy events (resultCopied s) ∧
      FamilyPath base s events (resultCopied s) ∧ ResultCopyDone c s (resultCopied s) := by
  let u := resultCopyStart s
  have setup := result_copy_setup s
  have grants := result_grants ready
  have part (n : Nat) :
      pairCode n = (List.replicate n copyPair).flatten := by
    induction n with
    | zero => rfl
    | succ n ih => simp [pairCode,ih,List.replicate_succ]; rfl
  have simulated := copy_prefix u (by rw [setup.target,ready.output]; exact c.outputValid)
    (by rw [setup.source,ready.stack]; exact point_valid c 576 (by decide))
    (by
      rw [setup.target,setup.source,ready.stack,ready.output]
      exact .inr (fun p hit => c.stackOutput p ⟨point_inside c 576 (by decide) p hit.2,hit.1⟩))
    (fun i => (grants _ i.isLt).1) (fun i => (grants _ i.isLt).2) 9 (by decide)
  have finish : resultCopied s = runDecoded (List.replicate 9 copyPair).flatten u := by
    unfold resultCopied
    rw [copy_code,run_append,part]
    rfl
  have mem : (resultCopied s).mem =
      copyWords s.mem (layout c.cpu).destination ((layout c.cpu).work+576#64) 18 := by
    rw [finish,simulated.memory,setup.source,setup.target,setup.memory,ready.stack,ready.output]
  have live : (resultCopied s).status = .Running := by
    rw [finish,simulated.live,setup.live,ready.live]
  have pc : s.pc = base + BitVec.ofNat 64 536 := ready.pc
  have checked := local_sites.2.2.2.2.2.1
  obtain ⟨events,replay⟩ := fragment_replay checked pc ready.code live
  refine ⟨events,replay,to_family_path (replay_linked (routine := .wrapper) replay
    (checkStraightLine_permitted checked)),⟨?_,?_,live,?_,?_⟩⟩
  · rw [finish,simulated.pc,setup.pc,ready.pc,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  · rw [finish,simulated.stack,setup.stack]
  · rw [mem]
    exact chosen_point s.mem _ _ 0#64 true
  · intro p away
    rw [mem]
    exact writeWords_outside _ _ _ _ p (caller_outside_delta _ c.outputValid p away)

def resultCopyEvents (pc sp dst : Word) : List InstructionObservation :=
  [⟨pc,pc+4#64,sp,sp,[]⟩,⟨pc+4#64,pc+8#64,sp,sp,[]⟩] ++ pairEventsSeries 9 (pc+8#64) sp (sp+576#64) dst

theorem result_copy_trace {base : Word} {c : Invocation base} {s : State} (ready : ResultCopyReady c s) :
    decodedEvents selectorResultCopy s = resultCopyEvents (base+536#64) (layout c.cpu).work (layout c.cpu).destination := by
  rw [copy_code,decodedEvents_append]
  have a := result_copy_setup s
  change decodedEvents resultCopySetup s ++ decodedEvents (pairCode 9) (resultCopyStart s) = _
  have src : (resultCopyStart s).readReg64 .x11 = s.sp+576#64 := a.source
  have dst : (resultCopyStart s).readReg64 .x12 = s.readReg64 .x21 := a.target
  have head : decodedEvents resultCopySetup s =
      [⟨s.pc,s.pc+4#64,s.sp,s.sp,[]⟩,⟨s.pc+4#64,s.pc+4#64+4#64,s.sp,s.sp,[]⟩] := rfl
  rw [series_events 9 _ (result_grants ready),a.pc,a.stack,src,dst,head,ready.pc,ready.stack,ready.output]
  simp only [resultCopyEvents,BitVec.add_assoc]
  rfl

end Crypto.BlsG1Add.Standard.ARM64
