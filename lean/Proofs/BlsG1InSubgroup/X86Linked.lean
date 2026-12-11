import Proofs.BlsG1InSubgroup.X86WrapperReplay
import Proofs.BlsG1Mul.X86StandardLinked
import Proofs.BlsG1Mul.X86ADXLinked

namespace Crypto.BlsG1InSubgroup.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG1InSubgroup.Image
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (Family LinkedReplay)

set_option maxRecDepth 16000

def pointBase (base : Val) : Val := base + BitVec.ofInt 64 x86MulPointDelta
def mulBase (base : Val) : Val := base + BitVec.ofInt 64 x86MulFieldDelta
def addBase (base : Val) : Val := base + BitVec.ofInt 64 x86AddFieldDelta

inductive LinkedImage where
  | wrapper
  | scalarStandard (r : Crypto.BlsG1Mul.Standard.X86_64.Image)
  | scalarADX (r : Crypto.BlsG1Mul.Standard.X86_64.ADX.Image)
  | mulStandard
  | mulADX
  | add

def linkedFamily (adx : Bool) (base : Val) : Family LinkedImage where
  bytes
    | .wrapper => (wrapperFamily adx base).bytes ()
    | .scalarStandard r => if adx then [] else (Crypto.BlsG1Mul.Standard.X86_64.family (pointBase base)).bytes r
    | .scalarADX r => if adx then (Crypto.BlsG1Mul.Standard.X86_64.ADX.family (pointBase base)).bytes r else []
    | .mulStandard => if adx then [] else (Crypto.BlsG1Double.Standard.X86_64.family 0).bytes .mul
    | .mulADX => if adx then (Crypto.BlsG1Double.Standard.X86_64.ADX.family 0).bytes .mul else []
    | .add => (Crypto.BlsG1Double.Standard.X86_64.family 0).bytes .add
  address
    | .wrapper => (wrapperFamily adx base).address ()
    | .scalarStandard r => (Crypto.BlsG1Mul.Standard.X86_64.family (pointBase base)).address r
    | .scalarADX r => (Crypto.BlsG1Mul.Standard.X86_64.ADX.family (pointBase base)).address r
    | .mulStandard => mulBase base
    | .mulADX => mulBase base
    | .add => addBase base
  decoder
    | .wrapper => (wrapperFamily adx base).decoder ()
    | .scalarStandard r => (Crypto.BlsG1Mul.Standard.X86_64.family (pointBase base)).decoder r
    | .scalarADX r => (Crypto.BlsG1Mul.Standard.X86_64.ADX.family (pointBase base)).decoder r
    | .mulStandard => (Crypto.BlsG1Double.Standard.X86_64.family 0).decoder .mul
    | .mulADX => (Crypto.BlsG1Double.Standard.X86_64.ADX.family 0).decoder .mul
    | .add => (Crypto.BlsG1Double.Standard.X86_64.family 0).decoder .add
  form
    | .wrapper => (wrapperFamily adx base).form ()
    | .scalarStandard r => (Crypto.BlsG1Mul.Standard.X86_64.family (pointBase base)).form r
    | .scalarADX r => (Crypto.BlsG1Mul.Standard.X86_64.ADX.family (pointBase base)).form r
    | .mulStandard => (Crypto.BlsG1Double.Standard.X86_64.family 0).form .mul
    | .mulADX => (Crypto.BlsG1Double.Standard.X86_64.ADX.family 0).form .mul
    | .add => (Crypto.BlsG1Double.Standard.X86_64.family 0).form .add
  observes
    | .wrapper => (wrapperFamily adx base).observes ()
    | .scalarStandard r => (Crypto.BlsG1Mul.Standard.X86_64.family (pointBase base)).observes r
    | .scalarADX r => (Crypto.BlsG1Mul.Standard.X86_64.ADX.family (pointBase base)).observes r
    | .mulStandard => (Crypto.BlsG1Double.Standard.X86_64.family 0).observes .mul
    | .mulADX => (Crypto.BlsG1Double.Standard.X86_64.ADX.family 0).observes .mul
    | .add => (Crypto.BlsG1Double.Standard.X86_64.family 0).observes .add
  observes_overlay := by
    intro region s m i
    cases region with
    | wrapper => exact (wrapperFamily adx base).observes_overlay () s m i
    | scalarStandard r => exact (Crypto.BlsG1Mul.Standard.X86_64.family (pointBase base)).observes_overlay r s m i
    | scalarADX r => exact (Crypto.BlsG1Mul.Standard.X86_64.ADX.family (pointBase base)).observes_overlay r s m i
    | mulStandard => exact (Crypto.BlsG1Double.Standard.X86_64.family 0).observes_overlay .mul s m i
    | mulADX => exact (Crypto.BlsG1Double.Standard.X86_64.ADX.family 0).observes_overlay .mul s m i
    | add => exact (Crypto.BlsG1Double.Standard.X86_64.family 0).observes_overlay .add s m i
  memory_effect := by
    intro region i form s m data live observed reads
    cases region with
    | wrapper => exact (wrapperFamily adx base).memory_effect form s m data live observed reads
    | scalarStandard r => exact (Crypto.BlsG1Mul.Standard.X86_64.family (pointBase base)).memory_effect form s m data live observed reads
    | scalarADX r => exact (Crypto.BlsG1Mul.Standard.X86_64.ADX.family (pointBase base)).memory_effect form s m data live observed reads
    | mulStandard => exact (Crypto.BlsG1Double.Standard.X86_64.family 0).memory_effect form s m data live observed reads
    | mulADX => exact (Crypto.BlsG1Double.Standard.X86_64.ADX.family 0).memory_effect form s m data live observed reads
    | add => exact (Crypto.BlsG1Double.Standard.X86_64.family 0).memory_effect form s m data live observed reads
  platform := by
    intro region i form s live
    cases region with
    | wrapper => exact (wrapperFamily adx base).platform form s live
    | scalarStandard r => exact (Crypto.BlsG1Mul.Standard.X86_64.family (pointBase base)).platform form s live
    | scalarADX r => exact (Crypto.BlsG1Mul.Standard.X86_64.ADX.family (pointBase base)).platform form s live
    | mulStandard => exact (Crypto.BlsG1Double.Standard.X86_64.family 0).platform form s live
    | mulADX => exact (Crypto.BlsG1Double.Standard.X86_64.ADX.family 0).platform form s live
    | add => exact (Crypto.BlsG1Double.Standard.X86_64.family 0).platform form s live

theorem lift_wrapper {adx : Bool} {base : Val} {a : Authority} {s t : Cpu} {events : List Event}
    (path : LinkedReplay (wrapperFamily adx base) a s events t) :
    LinkedReplay (linkedFamily adx base) a s events t := by
  induction path with
  | nil => exact .nil _
  | @step before after region i events data live fetched form observed grants path ih =>
    exact LinkedReplay.step (family := linkedFamily adx base) (r := .wrapper)
      live fetched form observed grants ih

theorem lift_scalarStandard {base : Val} {a : Authority} {s t : Cpu} {events : List Event}
    (path : LinkedReplay (Crypto.BlsG1Mul.Standard.X86_64.family (pointBase base)) a s events t) :
    LinkedReplay (linkedFamily false base) a s events t := by
  induction path with
  | nil => exact .nil _
  | @step before after region i events data live fetched form observed grants path ih =>
    exact LinkedReplay.step (family := linkedFamily false base) (r := .scalarStandard region)
      live fetched form observed grants ih

theorem lift_scalarADX {base : Val} {a : Authority} {s t : Cpu} {events : List Event}
    (path : LinkedReplay (Crypto.BlsG1Mul.Standard.X86_64.ADX.family (pointBase base)) a s events t) :
    LinkedReplay (linkedFamily true base) a s events t := by
  induction path with
  | nil => exact .nil _
  | @step before after region i events data live fetched form observed grants path ih =>
    exact LinkedReplay.step (family := linkedFamily true base) (r := .scalarADX region)
      live fetched form observed grants ih

theorem lift_mulStandard {base : Val} {a : Authority} {s t : Cpu}
    {ops : List Instr} {events : List Event} (path : Crypto.BlsFpMul.X86_64.StandardCall.Replay (mulBase base) a s ops events t) :
    LinkedReplay (linkedFamily false base) a s events t := by
  induction path with
  | nil => exact .nil _
  | step live fetched form observed grants _ ih =>
    exact LinkedReplay.step (family := linkedFamily false base) (r := .mulStandard)
      live fetched (.mul form) observed grants ih

theorem lift_mulADX {base : Val} {a : Authority} {s t : Cpu}
    {ops : List Instr} {events : List Event} (path : Crypto.BlsFpMul.X86_64.ADX.Replay (mulBase base) a s ops events t) :
    LinkedReplay (linkedFamily true base) a s events t := by
  induction path with
  | nil => exact .nil _
  | step live fetched form observed grants _ ih =>
    exact LinkedReplay.step (family := linkedFamily true base) (r := .mulADX)
      live fetched (.mul form) observed grants ih

theorem lift_add {adx : Bool} {base : Val} {a : Authority} {s t : Cpu}
    {ops : List Instr} {events : List Event} (path : Crypto.P256.ModAdd.X86_64.Replay Crypto.BlsFpAdd.StandardImage.x86Instructions (addBase base) a s ops events t) :
    LinkedReplay (linkedFamily adx base) a s events t := by
  induction path with
  | nil => exact .nil _
  | step live fetched form observed grants _ ih =>
    exact LinkedReplay.step (family := linkedFamily adx base) (r := .add)
      live fetched (.add form) observed grants ih

end Crypto.BlsG1InSubgroup.X86_64
