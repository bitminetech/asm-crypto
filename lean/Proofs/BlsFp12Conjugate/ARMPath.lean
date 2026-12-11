import Proofs.BlsFp12Conjugate.ARMSerial

namespace Crypto.BlsFp12Conjugate.ARM64

open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (replay_linked)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine checkStraightLine_permitted fragment_replay
  localInstruction local_codeLoaded routineImage)
open Crypto.HMACSHA256.ARM64 (restoreCode)

abbrev negCode := Crypto.BlsFp6NegStandard.ARM64.code

set_option maxRecDepth 18000 in
theorem callee_decodes :
    checkStraightLine (routineImage Crypto.BlsFp6NegStandard.arm64Instructions) 0 negCode = true := by
  decide +kernel

structure Path {base : Word} (c : Invocation base) (front middle last : List InstructionObservation) : Prop where
  prefixRun : Replay (Image.wrapper.program base) c.cpu beforeCall front (prepared c.cpu)
  calleeRun : Replay (Image.callee.program base) (called c.cpu) negCode middle (afterNeg c.cpu)
  suffixRun : Replay (Image.wrapper.program base) (afterNeg c.cpu) (restoreCode 96#64) last (complete c.cpu)
  linked : LinkedExecution base c.cpu
    (front ++ [instructionObservation call (prepared c.cpu)] ++ middle ++ last) (complete c.cpu)

private theorem keep_loaded {image other : Arm64.Program} {s t : Arm64.State}
    {ops : List Arm64.Instr} {events : List InstructionObservation}
    (run : Replay image s ops events t) (allowed : ops.all localInstruction = true)
    (loaded : other.CodeLoaded s.mem) : other.CodeLoaded t.mem := by
  induction run with
  | nil => exact loaded
  | @step cpu _ instruction _ _ _ _ _ _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at allowed
    exact ih allowed.2 (local_codeLoaded instruction allowed.1 cpu loaded)

set_option maxRecDepth 18000 in
theorem actual_path {base : Word} (c : Invocation base) (p : Prepared c.cpu (prepared c.cpu))
    (ready : CalleeReady c) (done : Returned c) (finish : SerialABI c) :
    ∃ a b d, Path c a b d := by
  have entry : c.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using c.pc
  have headLive : (prepared c.cpu).status = .Running := p.live.trans c.live
  obtain ⟨a, first⟩ := fragment_replay prefix_decodes entry c.wrapper headLive
  have before := checkStraightLine_permitted prefix_decodes
  have atCall : (prepared c.cpu).pc = base + 196#64 := p.cursor.trans (congrArg (· + 196#64) c.pc)
  have wrapper := keep_loaded first before c.wrapper
  have callee := keep_loaded first before c.callee
  have jump := fetched_call atCall headLive wrapper
  have atCallee : (called c.cpu).pc = calleeAddr base + BitVec.ofNat 64 0 := by simpa using ready.pc
  have calleeThere : (Image.callee.program base).CodeLoaded (called c.cpu).mem := by
    rw [ready.memory]
    exact callee
  obtain ⟨b, mid⟩ := fragment_replay callee_decodes atCallee calleeThere done.live
  have wrapperThere : (Image.wrapper.program base).CodeLoaded (called c.cpu).mem := by
    rw [ready.memory]
    exact wrapper
  have atSuffix := keep_loaded mid (checkStraightLine_permitted callee_decodes) wrapperThere
  obtain ⟨d, last⟩ := fragment_replay suffix_decodes done.pc atSuffix finish.live
  have firstLink := replay_linked (imageAt := linkedImage base) (routine := .wrapper) first before
  have midLink := replay_linked (imageAt := linkedImage base) (routine := .callee) mid (checkStraightLine_permitted callee_decodes)
  have lastLink := replay_linked (imageAt := linkedImage base) (routine := .wrapper) last (checkStraightLine_permitted suffix_decodes)
  exact ⟨a, b, d, first, mid, last, ((firstLink.append jump).append midLink).append lastLink⟩

end Crypto.BlsFp12Conjugate.ARM64
