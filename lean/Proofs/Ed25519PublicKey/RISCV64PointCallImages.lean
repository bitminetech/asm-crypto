import Proofs.Ed25519PublicKey.RISCV64PointFieldCall

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.Poly1305.RISCV64
open Crypto.RISCV64.SailPort

def PointOperation.callCount : PointOperation → Nat
  | .addition => 18
  | .doubling => 14

def PointOperation.callAt : PointOperation → Nat → PointCall
  | .addition, i => additionCalls[i]?.getD ⟨0, 0, .mul, .stack 0, .stack 0, .data (.stack 0)⟩
  | .doubling, i => doublingCalls[i]?.getD ⟨0, 0, .mul, .stack 0, .stack 0, .data (.stack 0)⟩

def fieldCallImage (f : PointOperation) (i : Nat) := (f.callAt i).callImage f
def fieldCallCode (f : PointOperation) (i : Nat) := (f.callAt i).callCode f

set_option maxRecDepth 16384 in
theorem fieldCalls_checked (f : PointOperation) (i : Fin f.callCount) :
    checkFragment (fieldCallImage f i.val) 0 (fieldCallCode f i.val) = true ∧
      ((fieldCallImage f i.val).all fun parcel => (decodeChunk parcel).any validPoly) = true := by
  cases f
  · exact (show ∀ j : Fin 18, checkFragment (fieldCallImage .addition j.val) 0
       (fieldCallCode .addition j.val) = true ∧
       ((fieldCallImage .addition j.val).all fun parcel => (decodeChunk parcel).any validPoly) = true
       by decide +kernel) i
  · exact (show ∀ j : Fin 14, checkFragment (fieldCallImage .doubling j.val) 0
       (fieldCallCode .doubling j.val) = true ∧
       ((fieldCallImage .doubling j.val).all fun parcel => (decodeChunk parcel).any validPoly) = true
       by decide +kernel) i

end Crypto.Ed25519.PublicKey.RISCV64
