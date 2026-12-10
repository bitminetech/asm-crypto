import Proofs.BlsG1Neg.ARM64ActualValue
import Proofs.BlsG1Neg.ARM64ActualLinked

namespace Crypto.BlsG1Neg.ARM64Actual
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsG1Neg.ARM64 (Word branch_register)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine checkStraightLine_permitted fragment_replay localInstruction local_codeLoaded routineImage)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)
open Crypto.ChaCha20.ARM64 (execute)

set_option maxRecDepth 8192 in
theorem prefix_decodes : checkStraightLine (routineImage image) 0 beforeCall = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem suffix_decodes : checkStraightLine (routineImage image) 148 afterCall = true := by decide +kernel

def samePlatform (s t : Arm64.State) : Prop :=
  t.vregs = s.vregs ∧ t.fpsr = s.fpsr ∧ t.tpidrEl0 = s.tpidrEl0 ∧ t.readReg64 .x18 = s.readReg64 .x18

private theorem call_register_frame (base : Word) (s : Arm64.State)
    (site : s.pc = base + BitVec.ofNat 64 144) :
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
    (site : (prepared s).pc = base + BitVec.ofNat 64 144) : samePlatform s (complete s) := by
  have first : RegisterFrame (fun n => n == 18) s (prepared s) :=
    decoded_register_frame _ beforeCall s (by decide +kernel)
  have jump : RegisterFrame (fun n => n == 18) (prepared s) (called s) :=
    call_register_frame base _ site
  have callee := Crypto.BlsFpNeg.ARM64.Standard.Actual.frame (called s)
  have returned : RegisterFrame (fun n => n == 18) (afterFp s) (complete s) :=
    decoded_register_frame _ afterCall (afterFp s) (by decide +kernel)
  exact ⟨returned.vectors.trans (callee.vectors.trans (jump.vectors.trans first.vectors)),
    returned.fpsr.trans (callee.fpsr.trans (jump.fpsr.trans first.fpsr)),
    returned.threadPointer.trans (callee.threadPointer.trans (jump.threadPointer.trans first.threadPointer)),
    (returned.regs 18#5 (by decide)).trans ((callee.regs 18#5 (by decide)).trans
      ((jump.regs 18#5 (by decide)).trans (first.regs 18#5 (by decide))))⟩

structure Path {base : Word} (c : Invocation base) (early callee suffix : List InstructionObservation) : Prop where
  first : Replay (Image.wrapper.program base) c.cpu beforeCall early (prepared c.cpu)
  middle : Replay (Image.callee.program base) (called c.cpu) Crypto.BlsFpNeg.ARM64.Standard.Actual.fullCode callee (afterFp c.cpu)
  last : Replay (Image.wrapper.program base) (afterFp c.cpu) afterCall suffix (complete c.cpu)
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
theorem actual_path {base : Word} (c : Invocation base) : ∃ first middle last, Path c first middle last := by
  have p := prefix_effect c.cpu c.prefixGrants
  have branch := call_outcome base c.cpu c.pc c.prefixGrants
  have pc : c.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using c.pc
  obtain ⟨a, early⟩ := fragment_replay prefix_decodes pc c.wrapperImage (p.live.trans c.live)
  have liveWrapper := early.keeps_code (checkStraightLine_permitted prefix_decodes) c.wrapperImage
  have calleeLoaded := keep_loaded early (checkStraightLine_permitted prefix_decodes) c.childImage
  have site : (prepared c.cpu).pc = base + 144#64 := by rw [p.pc, c.pc]
  have enters := fetched_call site (p.live.trans c.live) liveWrapper
  have sameMem : (called c.cpu).mem = (prepared c.cpu).mem := branch.memory.trans p.memory.symm
  have atCallee : (Crypto.BlsFpNeg.ARM64.Standard.Actual.image (childBase base)).CodeLoaded (called c.cpu).mem := by
    rw [sameMem]; exact calleeLoaded
  have valid : (Crypto.BlsFpNeg.ARM64.Standard.Actual.readWords (called c.cpu).mem ((called c.cpu).readReg64 .x0)).value < Crypto.BlsFpNeg.modulus := by
    rw [branch.memory, branch.source, input_staged c.cpu c.prefixGrants c.apart]
    exact c.canonicalY
  obtain ⟨b, callee⟩ := Crypto.BlsFpNeg.ARM64.Standard.Actual.native_trace branch.pc (branch.live.trans c.live) atCallee c.childOperands valid
  have wrapperAtCallee : (Image.wrapper.program base).CodeLoaded (called c.cpu).mem := by rw [sameMem]; exact liveWrapper
  have returnedWrapper := keep_loaded callee (checkStraightLine_permitted Crypto.BlsFpNeg.ARM64.Standard.Actual.image_decodes) wrapperAtCallee
  obtain ⟨d, suffix⟩ := fragment_replay suffix_decodes c.childSerial.2.1 returnedWrapper c.finished.2.2.2.1
  have firstPort := replay_linked (routine := .wrapper) early (checkStraightLine_permitted prefix_decodes)
  have midPort := replay_linked (routine := .callee) callee (checkStraightLine_permitted Crypto.BlsFpNeg.ARM64.Standard.Actual.image_decodes)
  have afterPort := replay_linked (routine := .wrapper) suffix (checkStraightLine_permitted suffix_decodes)
  exact ⟨a, b, d, early, callee, suffix, ((firstPort.append enters).append midPort).append afterPort⟩

#print axioms actual_path
end Crypto.BlsG1Neg.ARM64Actual
