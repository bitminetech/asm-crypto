import Proofs.Secp256k1PointMul.Code
import Proofs.Secp256k1PointAdd.X86Linked
import Proofs.Secp256k1PointDouble.X86Linked
import Proofs.P256ModPow.X86LinkedFamily

namespace Crypto.Secp256k1.PointMul.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64.Linked (Family LinkedReplay)
open Crypto.Poly1305.X86_64 (localAccesses localAccesses_overlay)
open Crypto.X25519.Invert.X86_64 (LinkedForm linked_platform)
open Crypto.ARM64.Imported (DataAccess)
open PointMulImage.X86_64

def addBase (base : Val) := base + BitVec.ofNat 64 addTarget

def doubleBase (base : Val) := base + BitVec.ofNat 64 doubleTarget

inductive Image where
  | main
  | add (child : PointAdd.X86_64.Image)
  | double (child : PointDouble.X86_64.Image)

def negate : Instr := ⟨.un .neg .q (.reg .rax), 3⟩

inductive ParentForm (i : Instr) : Prop
  | ordinary (known : LinkedForm i)
  | negate (same : i = negate)

def observes (s : Cpu) (i : Instr) : Option (List DataAccess) :=
  if i = negate then some [] else localAccesses s i

def family (base : Val) : Family Image where
  bytes
    | .main => instructions
    | .add child => (PointAdd.X86_64.family 0).bytes child
    | .double child => (PointDouble.X86_64.family 0).bytes child
  address
    | .main => base
    | .add child => (PointAdd.X86_64.family (addBase base)).address child
    | .double child => (PointDouble.X86_64.family (doubleBase base)).address child
  decoder
    | .main => decodeChunk
    | .add child => (PointAdd.X86_64.family 0).decoder child
    | .double child => (PointDouble.X86_64.family 0).decoder child
  form
    | .main => ParentForm
    | .add child => (PointAdd.X86_64.family 0).form child
    | .double child => (PointDouble.X86_64.family 0).form child
  observes
    | .main => observes
    | .add child => (PointAdd.X86_64.family 0).observes child
    | .double child => (PointDouble.X86_64.family 0).observes child
  observes_overlay := by
    intro r s mem op
    cases r with
    | main =>
      change observes {s with mem := mem} op = observes s op
      by_cases h : op = negate
      · simp only [observes, if_pos h]
      · simp only [observes, if_neg h]
        exact localAccesses_overlay s mem op
    | add child => exact (PointAdd.X86_64.family 0).observes_overlay child s mem op
    | double child => exact (PointDouble.X86_64.family 0).observes_overlay child s mem op
  memory_effect := by
    intro r op form s other data live observed reads
    cases r with
    | main =>
      change ParentForm op at form
      by_cases neg : op = negate
      · subst op
        exact Crypto.BlsFpNeg.X86_64.local_memory_effect _ s other data (.negate rfl) live observed reads
      · cases form with
        | ordinary known =>
          change observes s op = some data at observed
          rw [observes, if_neg neg] at observed
          exact LinkedForm.memory_effect known s other data live observed reads
        | negate same => exact (neg same).elim
    | add => exact (PointAdd.X86_64.family 0).memory_effect form s other data live observed reads
    | double => exact (PointDouble.X86_64.family 0).memory_effect form s other data live observed reads
  platform := by
    intro r op form s live
    cases r with
    | main =>
      change ParentForm op at form
      cases form with
      | ordinary known => exact linked_platform known s live
      | negate same =>
        exact Crypto.BlsFpNeg.X86_64.LocalForm.platform (.negate same) s live
    | add => exact (PointAdd.X86_64.family 0).platform form s live
    | double => exact (PointDouble.X86_64.family 0).platform form s live

theorem embed_add {base : Val} {a : Authority} {s t : Cpu} {events}
    (run : LinkedReplay (PointAdd.X86_64.family (addBase base)) a s events t) :
    LinkedReplay (family base) a s events t := by
  induction run with
  | nil => exact .nil _
  | @step before after image op data tail live fetched form seen grants step ih =>
    exact LinkedReplay.step (family := family base) (r := .add image) live fetched form seen grants ih

theorem embed_double {base : Val} {a : Authority} {s t : Cpu} {events}
    (run : LinkedReplay (PointDouble.X86_64.family (doubleBase base)) a s events t) :
    LinkedReplay (family base) a s events t := by
  induction run with
  | nil => exact .nil _
  | @step before after image op data tail live fetched form seen grants step ih =>
    exact LinkedReplay.step (family := family base) (r := .double image) live fetched form seen grants ih

end Crypto.Secp256k1.PointMul.X86_64
