import Proofs.Ed25519PublicKey.ARM64EncoderArithmeticGeometry
import Proofs.Ed25519PublicKey.ARM64PointFieldTrace

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.Poly1305.ARM64 (Replay routineImage decodeAt checkStraightLine fragment_replay checkStraightLine_permitted)
open Crypto.Reference.SHA512Block (Word)

inductive EncodeFieldCall
  | mulX | mulY | freezeX | freezeY

def EncodeFieldCall.args : EncodeFieldCall → List Arm64.Instr
  | .mulX => encodeXArgs
  | .mulY => encodeYArgs
  | .freezeX => encodeFreezeArgs 32#12
  | .freezeY => encodeFreezeArgs 64#12

def EncodeFieldCall.offset : EncodeFieldCall → Nat
  | .mulX => 68
  | .mulY => 84
  | .freezeX => 96
  | .freezeY => 108

def EncodeFieldCall.target : EncodeFieldCall → Word
  | .mulX | .mulY => 1280#64
  | .freezeX | .freezeY => 1152#64

def EncodeFieldCall.site (call : EncodeFieldCall) (s : Arm64.State) := runDecoded call.args s

def EncodeFieldCall.enter (call : EncodeFieldCall) (s : Arm64.State) :=
  encodeCallEntry call.offset call.target call.args s

def EncodeFieldCall.events (call : EncodeFieldCall) (s : Arm64.State) : List InstructionObservation :=
  decodedEvents call.args s ++
    [instructionObservation (.bl (call.target - BitVec.ofNat 64 call.offset)) (call.site s)]

private theorem EncodeFieldCall.checked (call : EncodeFieldCall) :
    checkStraightLine encodeProgram (call.offset - 4 * call.args.length) call.args = true ∧
      decodeAt encodeProgram call.offset = some (.bl (call.target - BitVec.ofNat 64 call.offset)) := by
  cases call <;> decide +kernel

private theorem EncodeFieldCall.stableSP (call : EncodeFieldCall) (s : Arm64.State) : (call.site s).sp = s.sp := by
  cases call <;> rfl

private def argsTrace (pc sp : Word) : Nat → List InstructionObservation
  | 0 => []
  | n + 1 => ⟨pc, pc + 4#64, sp, sp, []⟩ :: argsTrace (pc + 4#64) sp n

private theorem EncodeFieldCall.args_observed (call : EncodeFieldCall) (s : Arm64.State) :
    decodedEvents call.args s = argsTrace s.pc s.sp call.args.length := by
  cases call <;> rfl

private theorem calls_entry_regs {s t : Arm64.State} (call : EncodeFieldCall)
    (pc : (call.site s).pc = (call.site t).pc) (sp : (call.enter s).sp = (call.enter t).sp)
    (x0 : (call.enter s).readReg64 .x0 = (call.enter t).readReg64 .x0)
    (x1 : (call.enter s).readReg64 .x1 = (call.enter t).readReg64 .x1)
    (x2 : (call.enter s).readReg64 .x2 = (call.enter t).readReg64 .x2) :
    PublicRegisters [0#5, 1#5, 2#5, 30#5] (call.enter s) (call.enter t) := by
  let delta := call.target - BitVec.ofNat 64 call.offset
  have a := linkedBranch_effect (call.site s) delta
  have b := linkedBranch_effect (call.site t) delta
  refine ⟨a.target.trans ((congrArg (· + delta) pc).trans b.target.symm), sp, ?_⟩
  intro r member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact x0
  · exact x1
  · exact x2
  · exact a.link.trans ((congrArg (· + 4#64) pc).trans b.link.symm)

private theorem freeze_entry_regs {s t : Arm64.State} (call : EncodeFieldCall)
    (pc : (call.site s).pc = (call.site t).pc) (sp : (call.enter s).sp = (call.enter t).sp)
    (x0 : (call.enter s).readReg64 .x0 = (call.enter t).readReg64 .x0)
    (x1 : (call.enter s).readReg64 .x1 = (call.enter t).readReg64 .x1) :
    PublicRegisters [0#5, 1#5, 30#5] (call.enter s) (call.enter t) := by
  let delta := call.target - BitVec.ofNat 64 call.offset
  have a := linkedBranch_effect (call.site s) delta
  have b := linkedBranch_effect (call.site t) delta
  refine ⟨a.target.trans ((congrArg (· + delta) pc).trans b.target.symm), sp, ?_⟩
  intro r member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact x0
  · exact x1
  · exact a.link.trans ((congrArg (· + 4#64) pc).trans b.link.symm)

private theorem BLObserved (d : Word) {s t : Arm64.State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    instructionObservation (.bl d) s = instructionObservation (.bl d) t := by
  change (⟨s.pc, s.pc + d, s.sp, s.sp, []⟩ : InstructionObservation) = ⟨t.pc, t.pc + d, t.sp, t.sp, []⟩
  rw [pc, sp]

private theorem EncodeFieldCall.observed {base : Word} {s : Arm64.State} (call : EncodeFieldCall)
    (a : EncodeCall call.offset call.target call.args base s) : LinkedReplay s (call.events s) (call.enter s) := by
  have fit : call.offset < 2^64 := by cases call <;> decide
  have decoded := call.checked
  have native := encodeLinked_replays call.offset call.target call.args base s a fit decoded.1 decoded.2
  obtain ⟨_, prep⟩ := fragment_replay decoded.1 a.pc a.text a.live
  have accepted := checkStraightLine_permitted decoded.1
  have valid : call.args.all linkedInstruction = true := by
    apply List.all_eq_true.mpr
    intro i member
    simp [linkedInstruction, List.all_eq_true.mp accepted i member]
  have jump : ([.bl (call.target - BitVec.ofNat 64 call.offset)] : List Arm64.Instr).all linkedInstruction = true := by
    simp [linkedInstruction, linkedControl]
  unfold EncodeFieldCall.events
  rw [← prep.decoded_events]
  exact (LinkedReplay.from prep valid).append (LinkedReplay.from native.entry jump)

private theorem call_public {base : Word} {s t : Arm64.State} (call : EncodeFieldCall)
    (a : EncodeCall call.offset call.target call.args base s)
    (b : EncodeCall call.offset call.target call.args base t) (sp : s.sp = t.sp) :
    ∃ e, LinkedReplay s e (call.enter s) ∧ LinkedReplay t e (call.enter t) ∧ e.length = call.args.length + 1 := by
  have sameArgs : argsTrace s.pc s.sp call.args.length = argsTrace t.pc t.sp call.args.length := by
    rw [a.pc.trans b.pc.symm, sp]
  have args := (call.args_observed s).trans (sameArgs.trans (call.args_observed t).symm)
  have siteSP := (call.stableSP s).trans (sp.trans (call.stableSP t).symm)
  have target := BLObserved (call.target - BitVec.ofNat 64 call.offset) (a.site.trans b.site.symm) siteSP
  have same : call.events s = call.events t := congrArg₂ List.append args (congrArg (fun e => [e]) target)
  exact ⟨_, call.observed a, same.symm ▸ call.observed b, by simp only [EncodeFieldCall.events, List.length_append, decodedEvents_length, List.length_cons, List.length_nil]⟩

private theorem freezeBody_tracePublic {base : Word} {s t u v : Arm64.State} {x y : List InstructionObservation}
    (a : Replay (freezeProgram base) s freezeOps x u) (b : Replay (freezeProgram base) t freezeOps y v)
    (same : PublicRegisters [0#5, 1#5, 30#5] s t) : x = y := by
  have image : freezeProgram base = Crypto.Ed25519.Freeze.ARM64.image base :=
    congrArg (fun bytes => routineImage bytes base) fieldImages_checked.2.2.2
  rw [image] at a b
  exact Crypto.Ed25519.Freeze.ARM64.public_trace a b same

theorem encodeMulCall_tracePublic_count {base target : Word} {s t u v : Arm64.State}
    (call : EncodeFieldCall)
    (a : EncodeCall call.offset call.target call.args base s)
    (b : EncodeCall call.offset call.target call.args base t)
    (aBody : ∃ ev, Replay (fieldProgram .mul target) (call.enter s) (fieldOperations .mul) ev u)
    (bBody : ∃ ev, Replay (fieldProgram .mul target) (call.enter t) (fieldOperations .mul) ev v)
    (sp : s.sp = t.sp) (enteredSP : (call.enter s).sp = (call.enter t).sp)
    (x0 : (call.enter s).readReg64 .x0 = (call.enter t).readReg64 .x0)
    (x1 : (call.enter s).readReg64 .x1 = (call.enter t).readReg64 .x1)
    (x2 : (call.enter s).readReg64 .x2 = (call.enter t).readReg64 .x2) :
    ∃ e, LinkedReplay s e u ∧ LinkedReplay t e v ∧ e.length ≤ 4096 := by
  obtain ⟨before, p, q, count⟩ := call_public call a b sp
  obtain ⟨x, first⟩ := aBody
  obtain ⟨y, second⟩ := bBody
  have same := fieldCallee_tracePublic .mul first second (calls_entry_regs call (a.site.trans b.site.symm) enteredSP x0 x1 x2)
  have good : (fieldOperations .mul).all linkedInstruction = true := by decide +kernel
  refine ⟨before ++ x, p.append (LinkedReplay.from first good), q.append (same.symm ▸ LinkedReplay.from second good), ?_⟩
  have prefixBound : call.args.length ≤ 15 := by cases call <;> decide +kernel
  have calleeBound : (fieldOperations .mul).length ≤ 4080 := by decide +kernel
  simp only [List.length_append, count, first.decoded_events, decodedEvents_length]
  omega

theorem encodeFreezeCall_tracePublic_count {base target : Word} {s t u v : Arm64.State}
    (call : EncodeFieldCall)
    (a : EncodeCall call.offset call.target call.args base s)
    (b : EncodeCall call.offset call.target call.args base t)
    (aBody : ∃ ev, Replay (freezeProgram target) (call.enter s) freezeOps ev u)
    (bBody : ∃ ev, Replay (freezeProgram target) (call.enter t) freezeOps ev v)
    (sp : s.sp = t.sp) (enteredSP : (call.enter s).sp = (call.enter t).sp)
    (x0 : (call.enter s).readReg64 .x0 = (call.enter t).readReg64 .x0)
    (x1 : (call.enter s).readReg64 .x1 = (call.enter t).readReg64 .x1) :
    ∃ e, LinkedReplay s e u ∧ LinkedReplay t e v ∧ e.length ≤ 4096 := by
  obtain ⟨before, p, q, count⟩ := call_public call a b sp
  obtain ⟨x, first⟩ := aBody
  obtain ⟨y, second⟩ := bBody
  have same := freezeBody_tracePublic first second (freeze_entry_regs call (a.site.trans b.site.symm) enteredSP x0 x1)
  have good : freezeOps.all linkedInstruction = true := by decide +kernel
  refine ⟨before ++ x, p.append (LinkedReplay.from first good), q.append (same.symm ▸ LinkedReplay.from second good), ?_⟩
  have prefixBound : call.args.length ≤ 15 := by cases call <;> decide +kernel
  have calleeBound : freezeOps.length ≤ 4080 := by decide +kernel
  simp only [List.length_append, count, first.decoded_events, decodedEvents_length]
  omega

set_option maxRecDepth 8192 in
theorem encodeMulCall_tracePublic {base target : Word} {s t u v : Arm64.State}
    (call : EncodeFieldCall)
    (a : EncodeCall call.offset call.target call.args base s)
    (b : EncodeCall call.offset call.target call.args base t)
    (aBody : ∃ ev, Replay (fieldProgram .mul target) (call.enter s) (fieldOperations .mul) ev u)
    (bBody : ∃ ev, Replay (fieldProgram .mul target) (call.enter t) (fieldOperations .mul) ev v)
    (sp : s.sp = t.sp) (enteredSP : (call.enter s).sp = (call.enter t).sp)
    (x0 : (call.enter s).readReg64 .x0 = (call.enter t).readReg64 .x0)
    (x1 : (call.enter s).readReg64 .x1 = (call.enter t).readReg64 .x1)
    (x2 : (call.enter s).readReg64 .x2 = (call.enter t).readReg64 .x2) :
    ∃ e, LinkedReplay s e u ∧ LinkedReplay t e v := by
  obtain ⟨e, a', b', _⟩ := encodeMulCall_tracePublic_count call a b aBody bBody sp enteredSP x0 x1 x2
  exact ⟨e, a', b'⟩

set_option maxRecDepth 8192 in
theorem encodeFreezeCall_tracePublic {base target : Word} {s t u v : Arm64.State}
    (call : EncodeFieldCall)
    (a : EncodeCall call.offset call.target call.args base s)
    (b : EncodeCall call.offset call.target call.args base t)
    (aBody : ∃ ev, Replay (freezeProgram target) (call.enter s) freezeOps ev u)
    (bBody : ∃ ev, Replay (freezeProgram target) (call.enter t) freezeOps ev v)
    (sp : s.sp = t.sp) (enteredSP : (call.enter s).sp = (call.enter t).sp)
    (x0 : (call.enter s).readReg64 .x0 = (call.enter t).readReg64 .x0)
    (x1 : (call.enter s).readReg64 .x1 = (call.enter t).readReg64 .x1) :
    ∃ e, LinkedReplay s e u ∧ LinkedReplay t e v := by
  obtain ⟨e, a', b', _⟩ := encodeFreezeCall_tracePublic_count call a b aBody bBody sp enteredSP x0 x1
  exact ⟨e, a', b'⟩

end Crypto.Ed25519.PublicKey.ARM64
