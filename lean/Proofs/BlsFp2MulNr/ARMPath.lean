import Proofs.BlsFp2MulNr.ARMLinked
import Proofs.BlsFp2MulNr.ARMReturn

namespace Crypto.BlsFp2MulNr.ARM64

open Crypto.X25519.Add (Word)
open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (callerLeave run_append Replay checkStraightLine checkStraightLine_permitted
  fragment_replay localInstruction local_codeLoaded routineImage)

abbrev subCode := Crypto.BlsFpSub.ARM64.code
abbrev addCode := Crypto.BlsFpAdd.ARM64.code
def finalCode := copyStart ++ copy ++ callerLeave 48

set_option maxRecDepth 16000 in
theorem checked_parts :
    checkStraightLine (routineImage arm64Instructions) 0 beforeSub = true ∧
    checkStraightLine (routineImage Crypto.BlsFpSub.arm64Instructions) 0 subCode = true ∧
    checkStraightLine (routineImage arm64Instructions) 56 beforeAdd = true ∧
    checkStraightLine (routineImage Crypto.BlsFpAdd.arm64Instructions) 0 addCode = true ∧
    checkStraightLine (routineImage arm64Instructions) 72 finalCode = true := by decide +kernel

structure Loaded (base : Word) (s : Arm64.State) : Prop where
  images : ∀ image : Image, (image.program base).CodeLoaded s.mem

structure Trace where
  startEvents : List InstructionObservation
  subtract : List InstructionObservation
  arguments : List InstructionObservation
  addition : List InstructionObservation
  finish : List InstructionObservation

def Trace.events (trace : Trace) (s : Arm64.State) :=
  trace.startEvents ++ [instructionObservation subtractCall (subArgs s)] ++ trace.subtract ++
    trace.arguments ++ [instructionObservation additionCall (addArgs s)] ++ trace.addition ++ trace.finish

structure Route (base : Word) (s : Arm64.State) (trace : Trace) : Prop where
  start : Replay (Image.wrapper.program base) s beforeSub trace.startEvents (subArgs s)
  subPath : Replay (Image.subtract.program base) (subEntry s) subCode trace.subtract (afterSub s)
  args : Replay (Image.wrapper.program base) (afterSub s) beforeAdd trace.arguments (addArgs s)
  addPath : Replay (Image.addition.program base) (addEntry s) addCode trace.addition (afterAdd s)
  finish : Replay (Image.wrapper.program base) (afterAdd s) finalCode trace.finish (complete s)
  path : LinkedExecution base s (trace.events s) (complete s)

private theorem keep_loaded {image other : Arm64.Program} {s t : Arm64.State}
    {ops : List Arm64.Instr} {events : List InstructionObservation}
    (run : Replay image s ops events t) (allowed : ops.all localInstruction = true)
    (loaded : other.CodeLoaded s.mem) : other.CodeLoaded t.mem := by
  induction run with
  | nil => exact loaded
  | @step cpu _ instruction _ _ _ _ _ _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at allowed
    exact ih allowed.2 (local_codeLoaded instruction allowed.1 cpu loaded)

private theorem complete_effect (s : Arm64.State) : runDecoded finalCode (afterAdd s) = complete s := by
  simp only [finalCode, complete, afterCopy, atCopy, run_append]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4500000 in
theorem run (s : Arm64.State) (loaded : Loaded s.pc s) (live : s.status = .Running)
    (p : Prepared s (subArgs s)) (f : Subtracted s) (g : Added s) (fin : ABI s) :
    ∃ trace, Route s.pc s trace := by
  have subBefore : (subArgs s).status = .Running := p.live.trans live
  have subAfter : (afterSub s).status = .Running := f.live.trans live
  have addAfter : (afterAdd s).status = .Running := g.live.trans live
  have subEntered := subtract_branch s
  have addEntered := addition_branch s
  have middle : AdditionArgs (afterSub s) (addArgs s) := addition_args _
  have addBefore : (addArgs s).status = .Running := middle.live.trans subAfter
  have addSite : (addArgs s).pc = s.pc + 68#64 := by rw [middle.cursor, f.cursor, BitVec.add_assoc]; rfl
  have permits₁ := checkStraightLine_permitted checked_parts.1
  have permits₂ := checkStraightLine_permitted checked_parts.2.1
  have permits₃ := checkStraightLine_permitted checked_parts.2.2.1
  have permits₄ := checkStraightLine_permitted checked_parts.2.2.2.1
  have permits₅ := checkStraightLine_permitted checked_parts.2.2.2.2
  have entryPC : s.pc = s.pc + BitVec.ofNat 64 0 := by simp
  obtain ⟨a, start⟩ := fragment_replay checked_parts.1 entryPC (loaded.images .wrapper) subBefore
  have atSub (image : Image) := keep_loaded start permits₁ (loaded.images image)
  have callSub := subtract_call p.cursor subBefore (atSub .wrapper)
  have subLoaded (image : Image) : (image.program s.pc).CodeLoaded (subEntry s).mem := subEntered.mem.symm ▸ atSub image
  have subPC : (subEntry s).pc = (Image.subtract.program s.pc).base + BitVec.ofNat 64 0 := by
    change (subEntry s).pc = s.pc + BitVec.ofInt 64 arm64SubDelta + BitVec.ofNat 64 0
    rw [subEntered.target, p.cursor, BitVec.add_assoc, BitVec.add_zero]
    rfl
  obtain ⟨subSeen, subRun⟩ := fragment_replay checked_parts.2.1 subPC (subLoaded .subtract) subAfter
  have afterSubLoad (image : Image) := keep_loaded subRun permits₂ (subLoaded image)
  obtain ⟨argSeen, argRun⟩ := fragment_replay checked_parts.2.2.1 f.cursor (afterSubLoad .wrapper) addBefore
  have atAdd (image : Image) := keep_loaded argRun permits₃ (afterSubLoad image)
  have callAdd := addition_call addSite addBefore (atAdd .wrapper)
  have addLoaded (image : Image) : (image.program s.pc).CodeLoaded (addEntry s).mem := addEntered.mem.symm ▸ atAdd image
  have addPC : (addEntry s).pc = (Image.addition.program s.pc).base + BitVec.ofNat 64 0 := by
    change (addEntry s).pc = s.pc + BitVec.ofInt 64 arm64AddDelta + BitVec.ofNat 64 0
    rw [addEntered.target, addSite, BitVec.add_assoc, BitVec.add_zero]
    rfl
  obtain ⟨addSeen, addRun⟩ := fragment_replay checked_parts.2.2.2.1 addPC (addLoaded .addition) addAfter
  have afterAddLoad := keep_loaded addRun permits₄ (addLoaded .wrapper)
  obtain ⟨z, last⟩ := fragment_replay checked_parts.2.2.2.2 g.cursor afterAddLoad
    ((complete_effect s).symm ▸ fin.running)
  rw [complete_effect] at last
  have part₁ := replay_linked (routine := .wrapper) start permits₁
  have part₂ := replay_linked (routine := .subtract) subRun permits₂
  have part₃ := replay_linked (routine := .wrapper) argRun permits₃
  have part₄ := replay_linked (routine := .addition) addRun permits₄
  have part₅ := replay_linked (routine := .wrapper) last permits₅
  exact ⟨⟨a, subSeen, argSeen, addSeen, z⟩, start, subRun, argRun, addRun, last,
    (((((part₁.append callSub).append part₂).append part₃).append callAdd).append part₄).append part₅⟩

end Crypto.BlsFp2MulNr.ARM64
