import Proofs.Ed25519PublicKey.ARM64PointFieldTrace
import Proofs.Ed25519PublicKey.ARM64PowerPublicPointer
import Proofs.Ed25519PublicKey.ARM64PowerTrace
import Proofs.Ed25519PublicKey.ARM64PowerLatchTrace

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine checkStraightLine_permitted fragment_replay)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length)
open Crypto.Reference.SHA512Block (Word)

private theorem BLForms (d : Word) : ([Arm64.Instr.bl d] : List Arm64.Instr).all linkedInstruction = true := by
  simp [linkedInstruction, linkedControl]

private theorem powerArgs_replay {s : Arm64.State} {base : Word} {off : Nat} {code : List Arm64.Instr}
    (decoded : checkStraightLine powerProgram off code = true) (pc : s.pc = base + BitVec.ofNat 64 off)
    (text : (powerProgram base).CodeLoaded s.mem) (alive : (runDecoded code s).status = .Running) :
    LinkedReplay s (decodedEvents code s) (runDecoded code s) := by
  obtain ⟨_, prep⟩ := fragment_replay decoded pc text alive
  have allowed : code.all linkedInstruction = true := by
    apply List.all_eq_true.mpr
    intro i member
    simp [linkedInstruction, List.all_eq_true.mp (checkStraightLine_permitted decoded) i member]
  exact prep.decoded_events ▸ LinkedReplay.from prep allowed

private theorem powerArgs_tracePublic (mul : Bool) {s t : Arm64.State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents (if mul then powerProductArgs else powerSquareArgs) s =
      decodedEvents (if mul then powerProductArgs else powerSquareArgs) t := by
  cases mul <;>
    change ([⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩,
      ⟨s.pc + 4#64, s.pc + 4#64 + 4#64, s.sp, s.sp, []⟩,
      ⟨s.pc + 4#64 + 4#64, s.pc + 4#64 + 4#64 + 4#64, s.sp, s.sp, []⟩] : List InstructionObservation) =
      [⟨t.pc, t.pc + 4#64, t.sp, t.sp, []⟩,
       ⟨t.pc + 4#64, t.pc + 4#64 + 4#64, t.sp, t.sp, []⟩,
       ⟨t.pc + 4#64 + 4#64, t.pc + 4#64 + 4#64 + 4#64, t.sp, t.sp, []⟩] <;>
    rw [pc, sp]

private theorem branchObserved (d : Word) {s t : Arm64.State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    instructionObservation (.bl d) s = instructionObservation (.bl d) t := by
  change (⟨s.pc, s.pc + d, s.sp, s.sp, []⟩ : InstructionObservation) = ⟨t.pc, t.pc + d, t.sp, t.sp, []⟩
  rw [pc, sp]

private theorem argsStack (mul : Bool) (s : Arm64.State) :
    (runDecoded (if mul then powerProductArgs else powerSquareArgs) s).sp = s.sp := by cases mul <;> rfl

private theorem BLPublicRegs {s t : Arm64.State} (d : Word)
    (pc : s.pc = t.pc) (sp : (linkedBranch s d).sp = (linkedBranch t d).sp)
    (x0 : (linkedBranch s d).readReg64 .x0 = (linkedBranch t d).readReg64 .x0)
    (x1 : (linkedBranch s d).readReg64 .x1 = (linkedBranch t d).readReg64 .x1)
    (x2 : (linkedBranch s d).readReg64 .x2 = (linkedBranch t d).readReg64 .x2) :
    PublicRegisters [0#5, 1#5, 2#5, 30#5] (linkedBranch s d) (linkedBranch t d) := by
  have head := linkedBranch_effect s d
  have tail := linkedBranch_effect t d
  refine ⟨head.target.trans ((congrArg (· + d) pc).trans tail.target.symm), sp, ?_⟩
  intro r member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact x0
  · exact x1
  · exact x2
  · exact head.link.trans ((congrArg (· + 4#64) pc).trans tail.link.symm)

private theorem fieldMulPublic {base : Word} {s t u v : Arm64.State}
    (a : PowerMulPath base s u) (b : PowerMulPath base t v)
    (same : PublicRegisters [0#5, 1#5, 2#5, 30#5] s t) :
    ∃ e, LinkedReplay s e u ∧ LinkedReplay t e v ∧ e.length = (fieldOperations .mul).length := by
  obtain ⟨x, first⟩ := a
  obtain ⟨y, second⟩ := b
  have trace := fieldCallee_tracePublic .mul first second same
  have forms : (fieldOperations .mul).all linkedInstruction = true := by decide +kernel
  exact ⟨x, LinkedReplay.from first forms, trace.symm ▸ LinkedReplay.from second forms,
    by rw [first.decoded_events, decodedEvents_length]⟩

set_option maxRecDepth 8192 in
private theorem powerSquare_linkedTracePublic {base s t i} (a : PowerRoundPlacement base s i)
    (b : PowerRoundPlacement base t i) (sp : s.sp = t.sp) :
    ∃ e, LinkedReplay s e (squared s) ∧ LinkedReplay t e (squared t) ∧ e.length ≤ 4096 := by
  have l := squareArguments s
  have r := squareArguments t
  have site := a.squarePC.trans b.squarePC.symm
  have same : PublicRegisters [0#5, 1#5, 2#5, 30#5] (squareEntry s) (squareEntry t) :=
    BLPublicRegs _ site (l.2.2.2.1.trans (sp.trans r.2.2.2.1.symm))
      (l.1.trans ((congrArg (· + 32#64) sp).trans r.1.symm))
      (l.2.1.trans ((congrArg (· + 32#64) sp).trans r.2.1.symm))
      (l.2.2.1.trans ((congrArg (· + 32#64) sp).trans r.2.2.1.symm))
  have nativeS := powerRound_replays base s i a
  have nativeT := powerRound_replays base t i b
  obtain ⟨body, x, y, count⟩ := fieldMulPublic nativeS.square nativeT.square same
  have samePrepare : decodedEvents powerSquareArgs s = decodedEvents powerSquareArgs t :=
    powerArgs_tracePublic false (a.start.trans b.start.symm) sp
  have sameBranch := branchObserved (304#64 - 84#64) site ((argsStack false s).trans (sp.trans (argsStack false t).symm))
  have startS := powerArgs_replay power_decodes.2.2.1 a.start a.text a.squareLive
  have startT := powerArgs_replay power_decodes.2.2.1 b.start b.text b.squareLive
  have callS := LinkedReplay.from nativeS.squareLink (BLForms _)
  have callT := LinkedReplay.from nativeT.squareLink (BLForms _)
  have first := (startS.append callS).append x
  have second := (startT.append callT).append y
  rw [← samePrepare, ← sameBranch] at second
  exact ⟨_, first, second,
    by simp only [List.length_append, decodedEvents_length, List.length_cons, List.length_nil, count]; decide +kernel⟩

private theorem publicProbeActual {base s} (p : PowerProbeExecution base s) :
    LinkedReplay s (observeDecoded powerProbe s) (powerChosen s) := by
  obtain ⟨_, load⟩ := p.load
  have walked := (load.append p.shift).append p.branch
  have shape : (powerProbeLoad ++ [Crypto.X25519.Invert.ARM64.variableShift]) ++
      [Crypto.X25519.Invert.ARM64.skipProduct] = powerProbe := rfl
  rw [shape] at walked
  have linked := LinkedReplay.from walked (by decide +kernel)
  rw [← observations_exact walked]
  exact linked

set_option maxRecDepth 8192 in
private theorem powerProduct_linkedTracePublic {base s t i} (a : PowerRoundPlacement base s i)
    (b : PowerRoundPlacement base t i) (sp : (powerChosen (squared s)).sp = (powerChosen (squared t)).sp)
    (takesS : (powerChosen (squared s)).pc = base + 104#64)
    (takesT : (powerChosen (squared t)).pc = base + 104#64) :
    ∃ e, LinkedReplay (powerChosen (squared s)) e (multiplied s) ∧
      LinkedReplay (powerChosen (squared t)) e (multiplied t) ∧ e.length ≤ 4096 := by
  let left := powerChosen (squared s)
  let right := powerChosen (squared t)
  have l := productArguments s
  have r := productArguments t
  have a' := a.product takesS
  have b' := b.product takesT
  have site := a'.site.trans b'.site.symm
  have same : PublicRegisters [0#5, 1#5, 2#5, 30#5] (productEntry s) (productEntry t) :=
    BLPublicRegs _ site (l.2.2.2.1.trans (sp.trans r.2.2.2.1.symm))
      (l.1.trans ((congrArg (· + 32#64) sp).trans r.1.symm))
      (l.2.1.trans ((congrArg (· + 32#64) sp).trans r.2.1.symm)) (l.2.2.1.trans (sp.trans r.2.2.1.symm))
  obtain ⟨_, jumpS, nativeS⟩ := (powerRound_replays base s i a).product takesS
  obtain ⟨_, jumpT, nativeT⟩ := (powerRound_replays base t i b).product takesT
  obtain ⟨body, x, y, count⟩ := fieldMulPublic nativeS nativeT same
  have samePrepare : decodedEvents powerProductArgs left = decodedEvents powerProductArgs right :=
    powerArgs_tracePublic true (takesS.trans takesT.symm) sp
  have sameBranch := branchObserved (304#64 - 116#64) site
    ((argsStack true left).trans (sp.trans (argsStack true right).symm))
  have startS := powerArgs_replay power_decodes.2.2.2.2.2.1 takesS a'.text a'.siteLive
  have startT := powerArgs_replay power_decodes.2.2.2.2.2.1 takesT b'.text b'.siteLive
  have callS := LinkedReplay.from jumpS (BLForms _)
  have callT := LinkedReplay.from jumpT (BLForms _)
  have first := (startS.append callS).append x
  have second := (startT.append callT).append y
  rw [← samePrepare, ← sameBranch] at second
  exact ⟨_, first, second,
    by simp only [List.length_append, decodedEvents_length, List.length_cons, List.length_nil, count]; decide +kernel⟩

private theorem observed_count (code : List Arm64.Instr) (s : Arm64.State) :
    (observeDecoded code s).length = code.length := by
  induction code generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [observeDecoded, List.length_cons, ih]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem powerRound_linkedTracePublic_count {base s t i} (a : PowerRoundPlacement base s i)
    (b : PowerRoundPlacement base t i) (sp : s.sp = t.sp)
    (ptr : s.readReg64 .x21 = t.readReg64 .x21) :
    ∃ e, LinkedReplay s e (powerRound base s) ∧ LinkedReplay t e (powerRound base t) ∧ e.length ≤ 8256 := by
  obtain ⟨square, sqA, sqB, squareCount⟩ := powerSquare_linkedTracePublic a b sp
  have source := (square_keepsExponent a).trans (ptr.trans (square_keepsExponent b).symm)
  have sqSp (u : Arm64.State) (q : PowerRoundPlacement base u i) : (squared u).sp = u.sp :=
    (field_result .mul (squareEntry u) q.square).stack.trans (squareArguments u).2.2.2.1
  have afterSquare := (sqSp s a).trans (sp.trans (sqSp t b).symm)
  have probe := powerProbe_public i a.probe b.probe (a.squaredPC.trans b.squaredPC.symm) afterSquare source
  have probedA := publicProbeActual (powerRound_replays base s i a).probe
  have probedB := publicProbeActual (powerRound_replays base t i b).probe
  have midS := sqA.append probedA
  have midT := sqB.append (probe.symm ▸ probedB)
  have latchS := LinkedReplay.from (powerRound_latchPublic a) (by decide +kernel)
  have latchT := LinkedReplay.from (powerRound_latchPublic b) (by decide +kernel)
  have sameLatch : powerLatchEvents (base + 120#64) s.sp i = powerLatchEvents (base + 120#64) t.sp i := by rw [sp]
  have endT : LinkedReplay (powerRoundSelected base t) (powerLatchEvents (base + 120#64) s.sp i) (powerRound base t) :=
    sameLatch.symm ▸ latchT
  have probeCount : powerProbe.length ≤ 32 := by decide +kernel
  have select : ∃ e, LinkedReplay s e (powerRoundSelected base s) ∧ LinkedReplay t e (powerRoundSelected base t) ∧ e.length ≤ 8224 := by
    by_cases takes : Crypto.X25519.Invert.exponent.testBit i.val = true
    · have takesS := (powerRound_takesProduct base s i a).mpr takes
      have takesT := (powerRound_takesProduct base t i b).mpr takes
      have atProduct : (powerChosen (squared s)).sp = (powerChosen (squared t)).sp :=
        (chosen_stack (squared s)).trans (afterSquare.trans (chosen_stack (squared t)).symm)
      obtain ⟨prod, pA, pB, prodCount⟩ := powerProduct_linkedTracePublic a b atProduct takesS takesT
      rw [powerRoundSelected, if_pos takesS, powerRoundSelected, if_pos takesT]
      exact ⟨_, midS.append pA, midT.append pB, by simp only [List.length_append, observed_count]; omega⟩
    · have skipS := fun hit => takes ((powerRound_takesProduct base s i a).mp hit)
      have skipT := fun hit => takes ((powerRound_takesProduct base t i b).mp hit)
      rw [powerRoundSelected, if_neg skipS, powerRoundSelected, if_neg skipT]
      exact ⟨_, midS, midT, by simp only [List.length_append, observed_count]; omega⟩
  obtain ⟨body, first, second, count⟩ := select
  exact ⟨_, first.append latchS, second.append endT, by simp only [List.length_append, powerLatchEvents, List.length_cons, List.length_nil]; omega⟩

set_option maxRecDepth 8192 in
theorem powerRound_linkedTracePublic {base s t i} (a : PowerRoundPlacement base s i)
    (b : PowerRoundPlacement base t i) (sp : s.sp = t.sp)
    (ptr : s.readReg64 .x21 = t.readReg64 .x21) :
    ∃ e, LinkedReplay s e (powerRound base s) ∧ LinkedReplay t e (powerRound base t) := by
  obtain ⟨e, ps, pt, _⟩ := powerRound_linkedTracePublic_count a b sp ptr
  exact ⟨e, ps, pt⟩

end Crypto.Ed25519.PublicKey.ARM64
