import Proofs.Ed25519PointEncode.X86NativePath
import Proofs.SHA512Block.X86SeedCopyPublicTrace

namespace Crypto.Ed25519.PointEncode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event)
open Crypto.Poly1305.X86_64 (Replay)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.BlsFp6Mul.X86_64 (Subset permits_weaken)
open Crypto.Ed25519.FePow.X86_64 (LinkedReplay)
open Crypto.SHA512Block.X86_64
  (MachineSeedAccess MachineSeedReplay MachineSeedCallView seedDecode seedCall seedCallAccess blockObservation seedReplay_observed)

theorem NativePath.ofEncoder {base : Val} {auth : Authority} {s out : Cpu} {ops : List Instr} {events : List Event}
    (path : Replay encodeImage base auth s ops events out) : NativePath base auth s events out := by
  induction path with
  | nil => exact .nil _
  | step live fetched form observed grants _ ih =>
    exact .step live (.encoder fetched) (.standard (.ordinary (.localInstruction form)) observed) grants ih

theorem NativePath.ofMultiply {base : Val} {auth : Authority} {s out : Cpu} {ops : List Instr} {events : List Event}
    (path : Replay Crypto.Ed25519.FeMul.X86_64.instructions (multiplyBase base) auth s ops events out) :
    NativePath base auth s events out := by
  induction path with
  | nil => exact .nil _
  | step live fetched form observed grants _ ih =>
    exact .step live (.multiply fetched) (.standard (.ordinary (.localInstruction form)) observed) grants ih

theorem NativePath.ofFreeze {base : Val} {auth : Authority} {s out : Cpu} {ops : List Instr} {events : List Event}
    (path : Crypto.Ed25519.Freeze.X86_64.Replay Crypto.Ed25519.Freeze.x86Instructions
      (freezeBase base) auth s ops events out) : NativePath base auth s events out := by
  induction path with
  | nil => exact .nil _
  | step live fetched form observed grants _ ih =>
    exact .step live (.freeze fetched) (.freeze form observed) grants ih

theorem NativePath.ofPower {base : Val} {inner auth : Authority} {s out : Cpu} {events : List Event}
    (path : LinkedReplay (powerBase base) inner s events out) (subset : Subset inner auth) :
    NativePath base auth s events out := by
  have mul : powerBase base + BitVec.ofNat 64 Crypto.Ed25519.FePow.X86_64.multiplierOffset = multiplyBase base := by
    unfold powerBase multiplyBase
    rw [BitVec.add_assoc]
    rfl
  induction path with
  | nil => exact .nil _
  | step live fetched form observed grants _ ih =>
    apply NativePath.step live ?_ (.standard form observed) (permits_weaken subset grants) ih
    cases fetched with
    | wrapper found => exact .power found
    | multiply found => exact .multiply (mul ▸ found)

theorem NativePath.ofSeed {base : Val} {auth : Authority} {s out : Cpu} {ops : List Instr} {events : List Event}
    (path : MachineSeedReplay seedDecode encodeImage base auth s ops events out) :
    NativePath base auth s events out := by
  induction path with
  | nil => exact .nil _
  | step live fetched form observed grants _ ih => exact .step live (.dispatch fetched) (.seed form observed) grants ih

private theorem seedLength {base : Val} {auth : Authority} {s out : Cpu}
    {ops : List Instr} {events : List Event}
    (path : MachineSeedReplay seedDecode encodeImage base auth s ops events out) :
    events.length = ops.length := by
  induction path with
  | nil => rfl
  | step _ _ _ _ _ _ ih => exact congrArg Nat.succ ih

theorem NativePath.ofSeedAccess {base : Val} {auth : Authority} {s : Cpu} {ops : List Instr}
    (path : MachineSeedAccess seedDecode encodeImage base auth s ops) :
    ∃ events, NativePath base auth s events (run ops s) ∧ events.length = ops.length ∧ events = blockObservation ops s := by
  have ran := seedReplay_observed path
  exact ⟨_, .ofSeed ran, seedLength ran, rfl⟩

theorem NativePath.ofDirect {base : Val} {auth : Authority} {s : Cpu} {disp : Val}
    (live : s.ms = none)
    (view : MachineSeedCallView seedDecode encodeImage base auth s (X86.step (seedCall disp) s) disp) :
    NativePath base auth s [(s.rip, seedCall disp, seedCallAccess s)] (X86.step (seedCall disp) s) :=
  .step live (.dispatch view.fetched) (.standard (.ordinary (.directCall disp rfl)) rfl) view.grant (.nil _)

theorem powerPrefixPath {base : Val} (c : Invocation base) :
    ∃ events, NativePath base c.auth c.cpu events (powerEntry c.cpu) ∧ events.length = 13 ∧
      events = (blockObservation encodeSave c.cpu ++ blockObservation encodePowerArgs (saved c.cpu)) ++
        [((powerPrepared (saved c.cpu)).rip, seedCall powerDisplacement, seedCallAccess (powerPrepared (saved c.cpu)))] := by
  obtain ⟨savedEvents, savedPath, savedLength, savedEq⟩ := NativePath.ofSeedAccess (saved_placement c)
  obtain ⟨argEvents, args, argLength, argsEq⟩ := NativePath.ofSeedAccess (powerArgumentPlacement c)
  have direct := NativePath.ofDirect (powerArguments _ (saved_layout c).2.1).live (powerDirectPath c)
  refine ⟨_, (savedPath.append args).append direct, ?_, ?_⟩
  · simp only [List.length_append, savedLength, argLength]
    rfl
  · rw [savedEq, argsEq]

theorem FieldTail.nativeDispatch {base : Val} {c : Invocation base} {stage : FieldStage} {s : Cpu}
    (tail : FieldTail c stage s) : ∃ events, NativePath base c.auth s events (stage.called s) ∧ events.length ≤ 4 ∧
      events = blockObservation stage.arguments s ++
        [((run stage.arguments s).rip, seedCall stage.displacement, seedCallAccess (run stage.arguments s))] := by
  obtain ⟨events, first, length, observed⟩ := NativePath.ofSeedAccess (stage.argumentPlacement tail.pc tail.encoder c.encodingCode tail.live)
  have direct := NativePath.ofDirect (stage.argumentEffect s tail.live).live
    (stage.directPath c tail.pc tail.encoder tail.live tail.stack tail.targetCanonical)
  refine ⟨_, first.append direct, ?_, ?_⟩
  · simp only [List.length_append, length, List.length_singleton]
    cases stage <;> decide
  · rw [observed]

end Crypto.Ed25519.PointEncode.X86_64
