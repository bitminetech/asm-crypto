import Proofs.Ed25519PointDecode.X86NativePath

namespace Crypto.Ed25519.PointDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event)
open Crypto.Poly1305.X86_64 (Replay)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.BlsFp6Mul.X86_64 (Subset permits_weaken)
open Crypto.Ed25519.FePow.X86_64 (LinkedReplay)
open Crypto.SHA512Block.X86_64
  (MachineSeedAccess MachineSeedReplay MachineSeedCallView seedCall seedCallAccess blockObservation seedReplay_observed)

theorem NativePath.ofMultiply {base : Val} {auth : Authority} {s out : Cpu} {ops : List Instr} {events : List Event}
    (path : Replay Crypto.Ed25519.FeMul.X86_64.instructions (mulBase base) auth s ops events out) :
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
    (path : LinkedReplay (powBase base) inner s events out) (subset : Subset inner auth) :
    NativePath base auth s events out := by
  have mul : powBase base + BitVec.ofNat 64 Crypto.Ed25519.FePow.X86_64.multiplierOffset = mulBase base := by
    unfold powBase mulBase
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
    (path : MachineSeedReplay decode instructions base auth s ops events out) :
    NativePath base auth s events out := by
  induction path with
  | nil => exact .nil _
  | step live fetched form observed grants _ ih => exact .step live (.dispatch fetched) (.seed form observed) grants ih

private theorem seedLength {base : Val} {auth : Authority} {s out : Cpu}
    {ops : List Instr} {events : List Event}
    (path : MachineSeedReplay decode instructions base auth s ops events out) :
    events.length = ops.length := by
  induction path with
  | nil => rfl
  | step _ _ _ _ _ _ ih => exact congrArg Nat.succ ih

theorem NativePath.ofSeedAccess {base : Val} {auth : Authority} {s : Cpu} {ops : List Instr}
    (path : MachineSeedAccess decode instructions base auth s ops) :
    ∃ events, NativePath base auth s events (run ops s) ∧ events.length = ops.length ∧ events = blockObservation ops s := by
  have ran := seedReplay_observed path
  exact ⟨_, .ofSeed ran, seedLength ran, rfl⟩

theorem NativePath.ofDirect {base : Val} {auth : Authority} {s : Cpu} {disp : Val}
    (live : s.ms = none)
    (view : MachineSeedCallView decode instructions base auth s (X86.step (seedCall disp) s) disp) :
    NativePath base auth s [(s.rip, seedCall disp, seedCallAccess s)] (X86.step (seedCall disp) s) :=
  .step live (.dispatch view.fetched) (.standard (.ordinary (.directCall disp rfl)) rfl) view.grant (.nil _)

theorem NativePath.ofAdd {base : Val} {auth : Authority} {s out : Cpu} {ops : List Instr} {events : List Event}
    (path : Crypto.Ed25519.Add.X86_64.Replay Crypto.Ed25519.Add.X86_64.instructions (addBase base) auth s ops events out) :
    NativePath base auth s events out := by
  induction path with
  | nil => exact .nil _
  | step live fetched form seen grants _ ih =>
    exact .step live (.add fetched) (.standard (.ordinary (.localInstruction form)) seen) grants ih

theorem NativePath.ofSub {base : Val} {auth : Authority} {s out : Cpu} {ops : List Instr} {events : List Event}
    (path : Crypto.X25519.Add.X86_64.Replay Crypto.Ed25519.Sub.X86_64.instructions (subBase base) auth s ops events out) :
    NativePath base auth s events out := by
  induction path with
  | nil => exact .nil _
  | step live fetched form seen grants _ ih =>
    exact .step live (.sub fetched) (.standard (.ordinary (.localInstruction form)) seen) grants ih

end Crypto.Ed25519.PointDecode.X86_64
