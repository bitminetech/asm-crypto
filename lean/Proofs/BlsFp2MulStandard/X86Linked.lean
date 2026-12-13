import Proofs.BlsFp2MulStandard.X86Entry
import Proofs.BlsFp2SquareStandard.X86Linked

namespace Crypto.BlsFp2MulStandard.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64.Linked (Family LinkedReplay)
open Crypto.P256.ModAdd.X86_64 (LocalForm dataAccesses)

set_option maxRecDepth 10000
abbrev ImageId := Crypto.BlsFp2SquareStandard.X86_64.ImageId

def imageBytes (sha : Bool) (image : ImageId) : List (Array UInt8) :=
  match image with
  | .wrapper => if sha then Image.x86ShaInstructions else Image.x86Instructions
  | other => Crypto.BlsFp2SquareStandard.X86_64.imageBytes sha other

def imageAddress (sha : Bool) (base : Val) : ImageId → Val
  | .wrapper => base
  | .sub => callee sha .real base
  | .add => callee sha .leftSum base
  | .mul | .adx => callee sha .cross base

def family (sha : Bool) (base : Val) : Family ImageId :=
  { Crypto.BlsFp2SquareStandard.X86_64.family sha base with
      bytes := imageBytes sha
      address := imageAddress sha base }

private theorem wrapper_observes {i : Instr} (known : LocalForm i) (s : Cpu) :
    (family sha base).observes .wrapper s i = dataAccesses s i := by
  cases known with
  | select _ _ _ _ _ exactOp => subst i; rfl
  | selectRegister _ _ _ _ exactOp => subst i; rfl
  | scalar scalarOp =>
    obtain ⟨op, width⟩ := i
    obtain ⟨form, shape⟩ := scalarOp
    change op = form.op at shape
    subst op
    cases form <;> rfl

theorem wrapper_family {sha : Bool} {base : Val} {a : Authority} {s t : Cpu} {ops : List Instr}
    {events : List Crypto.X86_64.Event}
    (run : Crypto.P256.ModAdd.X86_64.Replay (imageBytes sha .wrapper) base a s ops events t) :
    LinkedReplay (family sha base) a s events t := by
  induction run with
  | nil => exact .nil _
  | step live fetched form seen grants _ ih =>
    have reported := (wrapper_observes (sha := sha) (base := base) form _).trans seen
    exact .step (family := family sha base) (r := .wrapper) live fetched (.wrapper form) reported grants ih

theorem sub_family {sha : Bool} {base : Val} {a : Authority} {s t : Cpu} {ops : List Instr}
    {events : List Crypto.X86_64.Event}
    (run : Crypto.BlsFpSub.X86_64.Standard.Replay (imageBytes sha .sub) (imageAddress sha base .sub) a s ops events t) :
    LinkedReplay (family sha base) a s events t := by
  induction run with
  | nil => exact .nil _
  | step live fetched form seen grants _ ih =>
    exact .step (family := family sha base) (r := .sub) live fetched (.sub form) seen grants ih

theorem add_family {sha : Bool} {base : Val} {a : Authority} {s t : Cpu} {ops : List Instr}
    {events : List Crypto.X86_64.Event}
    (run : Crypto.P256.ModAdd.X86_64.Replay (imageBytes sha .add) (imageAddress sha base .add) a s ops events t) :
    LinkedReplay (family sha base) a s events t := by
  induction run with
  | nil => exact .nil _
  | step live fetched form seen grants _ ih =>
    exact .step (family := family sha base) (r := .add) live fetched (.add form) seen grants ih

theorem mul_family {base : Val} {a : Authority} {s t : Cpu} {ops : List Instr}
    {events : List Crypto.X86_64.Event}
    (run : Crypto.BlsFpMul.X86_64.StandardCall.Replay (imageAddress false base .mul) a s ops events t) :
    LinkedReplay (family false base) a s events t := by
  induction run with
  | nil => exact .nil _
  | step live fetched form seen grants _ ih =>
    exact .step (family := family false base) (r := .mul) live fetched (.mul form) seen grants ih

theorem adx_family {base : Val} {a : Authority} {s t : Cpu} {ops : List Instr}
    {events : List Crypto.X86_64.Event}
    (run : Crypto.BlsFpMul.X86_64.ADX.Replay (imageAddress true base .adx) a s ops events t) :
    LinkedReplay (family true base) a s events t := by
  induction run with
  | nil => exact .nil _
  | step live fetched form seen grants _ ih =>
    exact .step (family := family true base) (r := .adx) live fetched (.adx form) seen grants ih

end Crypto.BlsFp2MulStandard.X86_64
