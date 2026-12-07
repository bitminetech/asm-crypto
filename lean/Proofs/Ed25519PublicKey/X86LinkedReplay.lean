import Models.SHA512CallerRebindImage
import Proofs.Ed25519PublicKey.X86PublicKeyExecution
import Proofs.Ed25519PublicKey.LinkedScope

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.SHA512Block.X86_64 (seedDecode wrapperImage wrapperInitImage updateImage finalImage blockImage
  decodeChunk seedCall seedCallAccess MachineSeedCallView MachineSeedPath)
open Crypto.Ed25519.PublicKey.RISCV64 (PointOperation)

def x86Profile (windows : Bool) : LinkedProfile := if windows then .x86Windows else .x86Unix

def imageBase (windows : Bool) (base : Val) (routine : LinkedRoutine) : Val :=
  base + (routineExtent (x86Profile windows) routine).1

def routineFetch (windows : Bool) (base : Val) (r : LinkedRoutine) (s : Cpu) : Option Instr :=
  let address := imageBase windows base r
  let generic := fun decode bytes => Crypto.X86_64.FieldReplay.fetch decode bytes address s
  match r with
  | .publicKey => generic seedDecode publicKeyImage
  | .expand => generic expandDecode (expandImage windows)
  | .pointMul => generic pointDecode pointMulImage
  | .pointAdd => generic seedDecode (pointImage .addition)
  | .pointDouble => generic seedDecode (pointImage .doubling)
  | .pointEncode => generic pointDecode encodeImage
  | .fieldPower => generic pointDecode powerImage
  | .fieldFreeze => Crypto.Ed25519.Freeze.X86_64.fetch freezeImage address s
  | .fieldMul => Crypto.Poly1305.X86_64.fetch (fieldImage .mul) address s
  | .fieldAdd => Crypto.X25519.Add.X86_64.fetch (fieldImage .add) address s
  | .fieldSub => Crypto.X25519.Add.X86_64.fetch (fieldImage .sub) address s
  | .sha512 => Crypto.X86_64.FieldReplay.fetch seedDecode
      Crypto.SHA512CallerRebindImage.X86_64.entry (imageBase windows base .sha512 + BitVec.ofNat 64 0) s
  | .shaInit => Crypto.Poly1305.X86_64.fetch
      Crypto.SHA512CallerRebindImage.X86_64.init (imageBase windows base .sha512 + BitVec.ofNat 64 80) s
  | .shaUpdate => Crypto.X86_64.FieldReplay.fetch seedDecode
      Crypto.SHA512CallerRebindImage.X86_64.update (imageBase windows base .sha512 + BitVec.ofNat 64 176) s
  | .shaFinal => Crypto.X86_64.FieldReplay.fetch seedDecode
      Crypto.SHA512CallerRebindImage.X86_64.final (imageBase windows base .sha512 + BitVec.ofNat 64 496) s
  | .shaBlocks => Crypto.X86_64.FieldReplay.fetch decodeChunk
      blockImage (imageBase windows base .sha512 + BitVec.ofNat 64 784) s


inductive LinkedForm (s : Cpu) : Instr → List DataAccess → Prop where
  | scalar {i data} : s.ms = none →
    Crypto.BlsFpNeg.X86_64.LocalForm i → Crypto.BlsFpNeg.X86_64.localAccesses s i = some data → LinkedForm s i data
  | field {i data} : s.ms = none →
    Crypto.Ed25519.Freeze.X86_64.LocalForm i →
    Crypto.Ed25519.Freeze.X86_64.localAccesses s i = some data → LinkedForm s i data
  | multiply {i data} : s.ms = none →
    Crypto.Poly1305.X86_64.LocalForm i → Crypto.Poly1305.X86_64.localAccesses s i = some data → LinkedForm s i data
  | control {i} : s.ms = none → PointControlForm i → LinkedForm s i []
  | direct (disp : Val) : (X86.step (seedCall disp) s).ms = none →
    LinkedForm s (seedCall disp) (seedCallAccess s)

inductive LinkedReplay (windows : Bool) (base : Val) (authority : Authority) : Cpu → List Event → Cpu → Prop where
  | nil (s : Cpu) : LinkedReplay windows base authority s [] s
  | step {s out i data events} (routine : LinkedRoutine) :
    routineFetch windows base routine s = some i → LinkedForm s i data →
    PermittedAccesses authority s i data →
    LinkedReplay windows base authority (X86.step i s) events out →
    LinkedReplay windows base authority s ((s.rip, i, data) :: events) out

def LinkedPath (windows : Bool) (base : Val) (authority : Authority) (s out : Cpu) : Prop :=
  ∃ events, LinkedReplay windows base authority s events out

theorem LinkedReplay.append {windows base authority s t out first second}
    (front : LinkedReplay windows base authority s first t)
    (back : LinkedReplay windows base authority t second out) :
    LinkedReplay windows base authority s (first ++ second) out := by
  induction front with
  | nil => exact back
  | step routine fetch form access tail ih => exact .step routine fetch form access (ih back)

theorem LinkedPath.trans {windows base authority s t out}
    (front : LinkedPath windows base authority s t) (back : LinkedPath windows base authority t out) :
    LinkedPath windows base authority s out := by
  obtain ⟨a, p⟩ := front
  obtain ⟨b, q⟩ := back
  exact ⟨a ++ b, p.append q⟩

theorem LinkedReplay.fromScalar {windows base authority routine decoder image address s out code events}
    (fetch : ∀ v, Crypto.X86_64.FieldReplay.fetch decoder image address v = routineFetch windows base routine v)
    (path : Crypto.X86_64.FieldReplay.Replay decoder image address authority s code events out) :
    LinkedReplay windows base authority s events out := by
  induction path with
  | nil => exact .nil _
  | step live found form observed grants tail ih =>
    rw [fetch] at found
    exact .step routine found (.scalar live form observed) grants ih

theorem LinkedReplay.fromField {windows base authority routine image address s out code events}
    (fetch : ∀ v, Crypto.X25519.Add.X86_64.fetch image address v = routineFetch windows base routine v)
    (path : Crypto.X25519.Add.X86_64.Replay image address authority s code events out) :
    LinkedReplay windows base authority s events out := by
  induction path with
  | nil => exact .nil _
  | step live found form observed grants tail ih =>
    rw [fetch] at found
    exact .step routine found (.multiply live form observed) grants ih

theorem LinkedReplay.fromMultiply {windows base authority routine image address s out code events}
    (fetch : ∀ v, Crypto.Poly1305.X86_64.fetch image address v = routineFetch windows base routine v)
    (path : Crypto.Poly1305.X86_64.Replay image address authority s code events out) :
    LinkedReplay windows base authority s events out := by
  induction path with
  | nil => exact .nil _
  | step live found form observed grants tail ih =>
    rw [fetch] at found
    exact .step routine found (.multiply live form observed) grants ih

theorem LinkedReplay.fromFreeze {windows base authority routine image address s out code events}
    (fetch : ∀ v, Crypto.Ed25519.Freeze.X86_64.fetch image address v = routineFetch windows base routine v)
    (path : Crypto.Ed25519.Freeze.X86_64.Replay image address authority s code events out) :
    LinkedReplay windows base authority s events out := by
  induction path with
  | nil => exact .nil _
  | step live found form observed grants tail ih =>
    rw [fetch] at found
    exact .step routine found (.field live form observed) grants ih

theorem LinkedPath.fromScalar {windows base authority routine decoder image address s out}
    (fetch : ∀ v, Crypto.X86_64.FieldReplay.fetch decoder image address v = routineFetch windows base routine v)
    (path : MachineSeedPath decoder image address authority s out) :
    LinkedPath windows base authority s out := by
  obtain ⟨_, events, steps⟩ := path
  exact ⟨events, LinkedReplay.fromScalar fetch steps⟩

theorem LinkedPath.fromCall {windows base authority routine decoder image address s disp}
    (fetch : ∀ v, Crypto.X86_64.FieldReplay.fetch decoder image address v = routineFetch windows base routine v)
    (view : MachineSeedCallView decoder image address authority s (X86.step (seedCall disp) s) disp) :
    LinkedPath windows base authority s (X86.step (seedCall disp) s) := by
  have fetched := (fetch s).symm.trans view.fetched
  exact ⟨_, .step routine fetched (.direct disp view.live) view.grant (.nil _)⟩

theorem LinkedPath.fromControlled {windows base authority routine image address s out}
    (fetch : ∀ v, Crypto.X86_64.FieldReplay.fetch pointDecode image address v = routineFetch windows base routine v)
    (path : PointLocalPath image address authority s out) :
    LinkedPath windows base authority s out := by
  induction path with
  | fragment p => exact .fromScalar fetch p
  | control live fetched form grants =>
    exact ⟨_, .step routine ((fetch _).symm.trans fetched) (.control live form) grants (.nil _)⟩
  | trans _ _ p q => exact p.trans q

end Crypto.Ed25519.PublicKey.X86_64
