import Proofs.BlsG1AddAffine.X86ADXCode
import Proofs.BlsG1Double.X86ADXLinked
import Proofs.Poly1305.X86Fragments

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1AddAffine.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.X86_64.Linked (Family LinkedReplay)

private abbrev doubleFamily := BlsG1Double.Standard.X86_64.ADX.family 0#64

inductive Image where
  | wrapper | add | sub | mul | double

def Image.original : Image → BlsG1Double.Standard.X86_64.ADX.Image
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | _ => .wrapper

def Image.bytes : Image → List (Array UInt8)
  | .wrapper => x86ADXInstructions
  | r => doubleFamily.bytes r.original

def Image.address (base : Val) : Image → Val
  | .wrapper => base
  | .double => base + BitVec.ofInt 64 x86ADXDoubleDelta
  | .add => base + BitVec.ofInt 64 x86ADXAddDelta
  | .sub => base + BitVec.ofInt 64 x86ADXSubDelta
  | .mul => base + BitVec.ofInt 64 x86ADXMulDelta

def Image.decoder : Image → Array UInt8 → Option Instr
  | .wrapper => decodeChunk
  | r => doubleFamily.decoder r.original

/-- The new wrapper and selector use the same scalar shapes and register CMOV
    semantics as the proved doubling wrapper. -/
def family (base : Val) : Family Image where
  bytes := Image.bytes
  address := Image.address base
  decoder := Image.decoder
  form r := doubleFamily.form r.original
  observes r := doubleFamily.observes r.original
  observes_overlay r := doubleFamily.observes_overlay r.original
  memory_effect := doubleFamily.memory_effect
  platform := doubleFamily.platform

def childImage : BlsG1Double.Standard.X86_64.ADX.Image → Image
  | .wrapper => .double
  | .add => .add
  | .sub => .sub
  | .mul => .mul

theorem child_address (base : Val) (r : BlsG1Double.Standard.X86_64.ADX.Image) :
    (family base).address (childImage r) =
      (BlsG1Double.Standard.X86_64.ADX.family (Image.double.address base)).address r := by
  cases r
  · rfl
  all_goals
    simp only [family, childImage, Image.address, BlsG1Double.Standard.X86_64.ADX.family,
      BlsG1Double.Standard.X86_64.ADX.Image.address, BitVec.add_assoc]
    congr 1

theorem lift_double {base : Val} {authority : Authority} {s t : Cpu} {events : List Crypto.X86_64.Event}
    (run : LinkedReplay (BlsG1Double.Standard.X86_64.ADX.family (Image.double.address base)) authority s events t) :
    LinkedReplay (family base) authority s events t := by
  induction run with
  | nil => exact .nil _
  | @step s t r i events data live fetch form observed grants tail ih =>
    have fetched : Crypto.X86_64.FieldReplay.fetch ((family base).decoder (childImage r))
        ((family base).bytes (childImage r)) ((family base).address (childImage r)) s = some i := by
      rw [child_address base r]
      cases r <;> exact fetch
    have formed : (family base).form (childImage r) i := by cases r <;> exact form
    have observed' : (family base).observes (childImage r) s i = some data := by
      cases r <;> exact observed
    exact .step live fetched formed observed' grants ih

theorem lift_add {base : Val} {a : Authority} {s t : Cpu} {ops : List Instr} {events : List Crypto.X86_64.Event}
    (child : Crypto.P256.ModAdd.X86_64.Replay Crypto.BlsFpAdd.StandardImage.x86Instructions (Image.add.address base) a s ops events t) :
    LinkedReplay (family base) a s events t := by
  induction child with
  | nil => exact .nil _
  | step live fetched form observed grants _ ih =>
    exact LinkedReplay.step (family := family base) (r := .add) live fetched (.add form) observed grants ih

theorem lift_sub {base : Val} {a : Authority} {s t : Cpu} {ops : List Instr} {events : List Crypto.X86_64.Event}
    (child : Crypto.BlsFpSub.X86_64.Standard.Replay Crypto.BlsFpSub.StandardImage.x86Instructions (Image.sub.address base) a s ops events t) :
    LinkedReplay (family base) a s events t := by
  induction child with
  | nil => exact .nil _
  | step live fetched form observed grants _ ih =>
    exact LinkedReplay.step (family := family base) (r := .sub) live fetched (.sub form) observed grants ih

theorem lift_mul {base : Val} {a : Authority} {s t : Cpu} {ops : List Instr} {events : List Crypto.X86_64.Event}
    (child : Crypto.BlsFpMul.X86_64.ADX.Replay (Image.mul.address base) a s ops events t) :
    LinkedReplay (family base) a s events t := by
  induction child with
  | nil => exact .nil _
  | step live fetched form observed grants _ ih =>
    exact LinkedReplay.step (family := family base) (r := .mul) live fetched (.mul form) observed grants ih

end Crypto.BlsG1AddAffine.X86_64.ADX
