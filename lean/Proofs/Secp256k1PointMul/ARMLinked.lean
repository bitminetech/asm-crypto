import Proofs.Secp256k1PointMul.Code
import Proofs.Secp256k1PointAdd.ARMFieldCalls
import Proofs.Secp256k1PointDouble.ARMFieldCalls
import Proofs.Poly1305.ARM64MacFragments

namespace Crypto.Secp256k1.PointMul.ARM64

open Arm64
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Poly1305.ARM64 (routineImage)
open PointMulImage.ARM64

def mulImage := routineImage instructions

def addBase (base : BitVec 64) := base + BitVec.ofNat 64 addTarget

def doubleBase (base : BitVec 64) := base + BitVec.ofNat 64 doubleTarget

inductive Image where
  | main
  | add (routine : PointAdd.ARM64.Routine)
  | double (routine : PointDouble.ARM64.Routine)

def imageAt (base : BitVec 64) : Image → Program
  | .main => mulImage base
  | .add routine => PointAdd.ARM64.imageAt (addBase base) routine
  | .double routine => PointDouble.ARM64.imageAt (doubleBase base) routine

theorem embed_add {base : BitVec 64} {s t : State} {events}
    (run : LinkedExecution (PointAdd.ARM64.imageAt (addBase base)) s events t) :
    LinkedExecution (imageAt base) s events t := by
  induction run with
  | nil s live => exact .nil s live
  | @step before after op image obs form live declared fetched rest ih =>
    exact @LinkedExecution.step Image (imageAt base) before after op (.add image) obs
      form live declared fetched ih

theorem embed_double {base : BitVec 64} {s t : State} {events}
    (run : LinkedExecution (PointDouble.ARM64.imageAt (doubleBase base)) s events t) :
    LinkedExecution (imageAt base) s events t := by
  induction run with
  | nil s live => exact .nil s live
  | @step before after op image obs form live declared fetched rest ih =>
    exact @LinkedExecution.step Image (imageAt base) before after op (.double image) obs
      form live declared fetched ih

theorem child_tables_agree (base : BitVec 64) :
    doubleBase base + 0x820#64 = base + 0xd50#64 ∧
    addBase base + 0xbe0#64 = base + 0xd50#64 := by
  simp [doubleBase, addBase, doubleTarget, addTarget, BitVec.add_assoc]

end Crypto.Secp256k1.PointMul.ARM64
