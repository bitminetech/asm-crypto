import Proofs.BlsG2Neg.ARM64Serial

namespace Crypto.BlsG2Neg.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (Replay checkStraightLine checkStraightLine_permitted fragment_replay localInstruction local_codeLoaded)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)
open Crypto.ChaCha20.ARM64 (execute)

abbrev FpImage := Crypto.BlsFp2NegStandard.ARM64.program
abbrev FpProgram := Crypto.BlsFp2NegStandard.ARM64.code

def samePlatform (s t : Arm64.State) : Prop :=
  t.vregs = s.vregs ∧ t.fpsr = s.fpsr ∧ t.tpidrEl0 = s.tpidrEl0 ∧ t.readReg64 .x18 = s.readReg64 .x18

private theorem call_register_frame (base : Word) (s : Arm64.State)
    (site : s.pc = base + BitVec.ofNat 64 arm64CallOffset) :
    RegisterFrame (fun n => n == 18) s (runDecoded [call] s) := by
  rw [call_effect base _ site]
  refine ⟨?_, rfl, rfl, rfl⟩
  intro r h
  have number : r.toNat = 18 := beq_iff_eq.mp h
  have index : r = 18#5 := BitVec.eq_of_toNat_eq number
  subst r
  exact branch_register _ _ _ (by decide)

set_option maxRecDepth 8192 in
theorem serial_platform (base : Word) (s : Arm64.State)
    (site : (prepared s).pc = base + BitVec.ofNat 64 arm64CallOffset) : samePlatform s (complete s) := by
  have first : RegisterFrame (fun n => n == 18) s (prepared s) :=
    decoded_register_frame _ beforeCall s (by decide +kernel)
  have jump : RegisterFrame (fun n => n == 18) (prepared s) (called s) :=
    call_register_frame base _ site
  have callee : RegisterFrame (fun n => n == 18) (called s) (afterFp2 s) :=
    decoded_register_frame _ FpProgram (called s) (by decide +kernel)
  have returned : RegisterFrame (fun n => n == 18) (afterFp2 s) (complete s) :=
    decoded_register_frame _ afterCall (afterFp2 s) (by decide +kernel)
  exact ⟨returned.vectors.trans (callee.vectors.trans (jump.vectors.trans first.vectors)),
    returned.fpsr.trans (callee.fpsr.trans (jump.fpsr.trans first.fpsr)),
    returned.threadPointer.trans (callee.threadPointer.trans (jump.threadPointer.trans first.threadPointer)),
    (returned.regs 18#5 (by decide)).trans ((callee.regs 18#5 (by decide)).trans
      ((jump.regs 18#5 (by decide)).trans (first.regs 18#5 (by decide))))⟩

structure Path {base : Word} (c : Invocation base) (early callee suffix : List InstructionObservation) : Prop where
  first : Replay (Image.wrapper.program base) c.cpu beforeCall early (prepared c.cpu)
  middle : Replay (Image.callee.program base) (called c.cpu) FpProgram callee (afterFp2 c.cpu)
  last : Replay (Image.wrapper.program base) (afterFp2 c.cpu) afterCall suffix (complete c.cpu)
  linked : LinkedExecution base c.cpu
    (early ++ [instructionObservation call (prepared c.cpu)] ++ callee ++ suffix) (complete c.cpu)

private theorem keep_loaded {runningImage protectedImage : Arm64.Program} {s t : Arm64.State}
    {code : List Arm64.Instr} {events : List InstructionObservation}
    (run : Replay runningImage s code events t) (allowed : code.all localInstruction = true)
    (loaded : protectedImage.CodeLoaded s.mem) : protectedImage.CodeLoaded t.mem := by
  induction run with
  | nil => exact loaded
  | @step state _ instruction _ _ _ _ _ _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at allowed
    exact ih allowed.2 (local_codeLoaded instruction allowed.1 state loaded)

set_option maxRecDepth 8192 in
theorem fp2_decodes : checkStraightLine Crypto.BlsFp2NegStandard.ARM64.program 0 FpProgram = true := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem actual_path {base : Word} (c : Invocation base) (start : Prepared c) (ready : CalleeReady c)
    (returned : Fp2Returned c) (finished : SerialResult c) :
    ∃ first middle last, Path c first middle last := by
  have pc : c.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using c.pc
  obtain ⟨a, early⟩ := fragment_replay prefix_decodes pc c.wrapperImage start.live
  have liveWrapper := early.keeps_code (checkStraightLine_permitted prefix_decodes) c.wrapperImage
  have calleeLoaded := keep_loaded early (checkStraightLine_permitted prefix_decodes) c.fpImage
  have enters := fetched_call start.pc start.live liveWrapper
  have atCallee : (FpImage (calleeBase base)).CodeLoaded (called c.cpu).mem := by
    exact (congrArg (FpImage (calleeBase base)).CodeLoaded ready.memory).mpr calleeLoaded
  have entryPC : (called c.cpu).pc = calleeBase base + BitVec.ofNat 64 0 := by
    simpa using ready.pc
  obtain ⟨b, callee⟩ := fragment_replay fp2_decodes entryPC atCallee returned.live
  have wrapperAtCallee : (Image.wrapper.program base).CodeLoaded (called c.cpu).mem := by
    exact (congrArg (Image.wrapper.program base).CodeLoaded ready.memory).mpr liveWrapper
  have returnedWrapper := keep_loaded callee (checkStraightLine_permitted fp2_decodes) wrapperAtCallee
  obtain ⟨d, suffix⟩ := fragment_replay suffix_decodes returned.pc returnedWrapper finished.live
  have firstPort := replay_linked (routine := .wrapper) early (checkStraightLine_permitted prefix_decodes)
  have midPort := replay_linked (routine := .callee) callee
    (checkStraightLine_permitted fp2_decodes)
  have afterPort := replay_linked (routine := .wrapper) suffix (checkStraightLine_permitted suffix_decodes)
  exact ⟨a, b, d, early, callee, suffix, ((firstPort.append enters).append midPort).append afterPort⟩

end Crypto.BlsG2Neg.ARM64
