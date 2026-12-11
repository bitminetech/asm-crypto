import Proofs.Ed25519PointMul.ARM64RoundSuffix

namespace Crypto.Ed25519.PointMul.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Ed25519.PointEncode (PointBytes WellFormed fields)
open Crypto.Ed25519.PointAdd.ARM64 (pointAt)
open Crypto.Ed25519.PublicKey.ARM64
  (SelectInput selectPrefix selectPrefix_effect scalarSelected scalarAddress afterMulLatch mulLatch_effect)

abbrev DoubleCall (base : Word) := Crypto.Ed25519.PointDouble.ARM64.Invocation (base + BitVec.ofNat 64 doubleOffset)
abbrev AddCall (base : Word) := Crypto.Ed25519.PointAdd.ARM64.Invocation (base + BitVec.ofNat 64 addOffset)

structure ChildResult (s out : State) (isAdd : Bool) : Prop where
  pc : out.pc = s.pc + (if isAdd then 16 else 12)
  status : out.status = .Running
  sp : out.sp = s.sp
  vectors : out.vregs = s.vregs
  fpsr : out.fpsr = s.fpsr
  threadPointer : out.tpidrEl0 = s.tpidrEl0
  regs : ∀ i : Fin 12, Crypto.HMACSHA256.ARM64.savedRegister i.val ≠ .lr →
    out.readReg64 (Crypto.HMACSHA256.ARM64.savedRegister i.val) =
    s.readReg64 (Crypto.HMACSHA256.ARM64.savedRegister i.val)
  outside : ∀ p, ¬(Region.Contains ⟨s.sp - (if isAdd then 736 else 544), if isAdd then 736 else 544⟩ p) →
    ¬(Region.Contains ⟨s.sp + (if isAdd then 0 else 128), 128⟩ p) → out.mem.cells p = s.mem.cells p
  coords : (fields (pointAt out (s.sp + if isAdd then 0 else 128))).point =
    if isAdd then Crypto.Ed25519.PublicKey.add (fields (pointAt s (s.sp + 128))).point
      (fields (pointAt s (s.sp + 256))).point
    else Crypto.Ed25519.PublicKey.double (fields (pointAt s s.sp)).point
  valid : WellFormed (pointAt out (s.sp + if isAdd then 0 else 128))

set_option maxHeartbeats 1000000 in
theorem doublePath {base : Word} {s : State} (pc : s.pc = base + 208#64)
    (text : (pointMulProgram base).CodeLoaded s.mem) (live : s.status = .Running)
    (child : DoubleCall base) (enter : child.cpu = doubleEntered s) :
    ∃ out events, LinkedExecution (image base) s events out ∧ events.length ≤ 1443 ∧ ChildResult s out false := by
  obtain ⟨setupEvents, setup, setupCount⟩ := doubleCall pc text live
  obtain ⟨out, events, run, count, value, frame, _⟩ := doubling child
  have args := doubleArguments s
  have path := widenImage run Routine.doublePoint (fun _ => rfl)
  rw [enter] at path
  have input : Crypto.Ed25519.PointDouble.ARM64.input child.cpu = pointAt s s.sp := by
    unfold Crypto.Ed25519.PointDouble.ARM64.input
      Crypto.Ed25519.PointDouble.ARM64.inputRegion Crypto.Ed25519.PointDouble.ARM64.pointAt pointAt
    rw [enter, args.x0, args.memory]
    simp
  have output : Crypto.Ed25519.PointDouble.ARM64.output child.cpu out = pointAt out (s.sp + 128#64) := by
    unfold Crypto.Ed25519.PointDouble.ARM64.output
      Crypto.Ed25519.PointDouble.ARM64.outputRegion Crypto.Ed25519.PointDouble.ARM64.pointAt pointAt
    rw [enter, args.x1]
    rfl
  refine ⟨out, _, setup.append path, ?_, ⟨?_, value.running, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [List.length_append, setupCount]
    omega
  · exact value.link.trans (congrArg (fun x : State => x.readReg64 .lr) enter |>.trans args.link)
  · exact value.stack.trans (congrArg State.sp enter |>.trans args.stack)
  · exact value.abi.vectors.trans ((congrArg State.vregs enter).trans rfl)
  · exact value.abi.fpsr.trans ((congrArg State.fpsr enter).trans rfl)
  · exact value.abi.threadPointer.trans ((congrArg State.tpidrEl0 enter).trans rfl)
  · intro i notLink
    rw [value.saved, enter]
    exact args.saved _ (by decide +revert) (by decide +revert) (by decide +revert) notLink
  · intro p outsideStack outsideResult
    have one := frame p
    unfold Crypto.Ed25519.PointDouble.ARM64.borrow Crypto.Ed25519.PointDouble.ARM64.stackRegion
      Crypto.Ed25519.PointDouble.ARM64.outputRegion at one
    rw [enter, args.stack, args.x1] at one
    exact (one (fun h => h.elim outsideStack outsideResult)).trans (congrArg (·.cells p) args.memory)
  · simpa only [input, output, Bool.false_eq_true, if_false] using value.coordinates
  · simpa only [output, Bool.false_eq_true, if_false] using value.valid

set_option maxHeartbeats 1000000 in
theorem addPath {base : Word} {s : State} (pc : s.pc = base + 220#64)
    (text : (pointMulProgram base).CodeLoaded s.mem) (live : s.status = .Running)
    (child : AddCall base) (enter : child.cpu = addEntered s) :
    ∃ out events, LinkedExecution (image base) s events out ∧ events.length ≤ 1699 ∧ ChildResult s out true := by
  obtain ⟨setupEvents, setup, setupCount⟩ := addCall pc text live
  obtain ⟨out, events, run, count, value, frame, _⟩ := addition child
  have args := addArguments s
  have path := widenImage run Routine.addPoint (fun _ => rfl)
  rw [enter] at path
  have input : Crypto.Ed25519.PointAdd.ARM64.input child.cpu = pointAt s (s.sp + 128#64) := by
    unfold Crypto.Ed25519.PointAdd.ARM64.input
      Crypto.Ed25519.PointAdd.ARM64.inputRegion Crypto.Ed25519.PointAdd.ARM64.pointAt
    rw [enter, args.x0, args.memory]
    simp
  have right : Crypto.Ed25519.PointAdd.ARM64.rightInput child.cpu = pointAt s (s.sp + 256#64) := by
    unfold Crypto.Ed25519.PointAdd.ARM64.rightInput
      Crypto.Ed25519.PointAdd.ARM64.rightRegion pointAt
    rw [enter, args.x1, args.memory]
    rfl
  have output : Crypto.Ed25519.PointAdd.ARM64.output child.cpu out = pointAt out s.sp := by
    unfold Crypto.Ed25519.PointAdd.ARM64.output
      Crypto.Ed25519.PointAdd.ARM64.outputRegion Crypto.Ed25519.PointAdd.ARM64.pointAt
    rw [enter, args.x2 rfl]
  refine ⟨out, _, setup.append path, ?_, ⟨?_, value.running, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [List.length_append, setupCount]
    omega
  · exact value.link.trans (congrArg (fun x : State => x.readReg64 .lr) enter |>.trans args.link)
  · exact value.stack.trans (congrArg State.sp enter |>.trans args.stack)
  · exact value.abi.vectors.trans ((congrArg State.vregs enter).trans rfl)
  · exact value.abi.fpsr.trans ((congrArg State.fpsr enter).trans rfl)
  · exact value.abi.threadPointer.trans ((congrArg State.tpidrEl0 enter).trans rfl)
  · intro i notLink
    rw [value.saved, enter]
    exact args.saved _ (by decide +revert) (by decide +revert) (by decide +revert) notLink
  · intro p outsideStack outsideResult
    have one := frame p
    unfold Crypto.Ed25519.PointAdd.ARM64.borrow Crypto.Ed25519.PointAdd.ARM64.stackRegion
      Crypto.Ed25519.PointAdd.ARM64.outputRegion at one
    rw [enter, args.stack, args.x2 rfl] at one
    exact (one (fun h => h.elim outsideStack (by simpa using outsideResult))).trans
      (congrArg (·.cells p) args.memory)
  · change (fields (pointAt out (s.sp + 0#64))).point =
      Crypto.Ed25519.PublicKey.add (fields (pointAt s (s.sp + 128#64))).point
        (fields (pointAt s (s.sp + 256#64))).point
    rw [BitVec.add_zero, ← output, ← input, ← right]
    exact value.coordinates
  · change WellFormed (pointAt out (s.sp + 0#64))
    rw [BitVec.add_zero, ← output]
    exact value.valid

end Crypto.Ed25519.PointMul.ARM64
