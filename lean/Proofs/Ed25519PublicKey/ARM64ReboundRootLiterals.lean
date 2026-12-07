import Proofs.Ed25519PublicKey.ARM64ReboundParentGrants
import Proofs.Ed25519PublicKey.CallerGeometry

namespace Crypto.Ed25519.PublicKey.ARM64.Rebound

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Ed25519.PublicKey (CallerGeometry LinkedLiteral LinkedProfile literalRegion)
open Crypto.Reference.SHA512Block (Word)

def reboundProfile (windows : Bool) : LinkedProfile := if windows then .armWindows else .armUnix

private theorem poolOffset (base a b c d z j : Word) (sum : a + b + c + d = z) :
    base + a + b + c + (d + j) = base + z + j := by
  calc
    _ = base + (a + b + c + d) + j := by ac_rfl
    _ = _ := by rw [sum]

private theorem literalAddress (windows : Bool) (base : Word) (pool : LinkedLiteral) (j : Nat)
    (i : Nat) (loc : i = (match pool with
      | .roundConstants => 0
      | .initialHash => 640
      | .blockCount => 704
      | _ => 0) + j)
    (kind : pool = .roundConstants ∨ pool = .initialHash ∨ pool = .blockCount) :
    hashBase windows (base + 832#64) + 1640#64 + BitVec.ofNat 64 i =
      (literalRegion (reboundProfile windows) base pool).base + BitVec.ofNat 64 j := by
  subst i
  rw [BitVec.ofNat_add]
  rcases kind with rfl | rfl | rfl <;> cases windows <;>
    apply poolOffset <;> decide +kernel

theorem rootSHARead {windows : Bool} {base : Word} {s : Arm64.State}
    (geometry : CallerGeometry (reboundProfile windows) base s.sp (s.readReg64 .x0) (s.readReg64 .x1))
    (read : ∀ pool : LinkedLiteral, ∀ p, (literalRegion (reboundProfile windows) base pool).Contains p →
      s.mem.canRead p 1 = true) :
    ∀ i < 712, s.mem.canRead (hashBase windows (base + 832#64) + 1640#64 + BitVec.ofNat 64 i) 1 = true := by
  intro i fit
  have select (pool : LinkedLiteral) (j : Nat)
      (inside : j < (literalRegion (reboundProfile windows) base pool).bytes)
      (offset : hashBase windows (base + 832#64) + 1640#64 + BitVec.ofNat 64 i =
        (literalRegion (reboundProfile windows) base pool).base + BitVec.ofNat 64 j) :
      s.mem.canRead (hashBase windows (base + 832#64) + 1640#64 + BitVec.ofNat 64 i) 1 = true :=
    (congrArg (fun p : Word => s.mem.canRead p 1 = true) offset).mpr
      (read pool _ (caller_region_contains_offset _ (geometry.literalExtent pool) j inside))
  by_cases round : i < 640
  · exact select .roundConstants i (by cases windows <;> exact round)
      (literalAddress windows base .roundConstants i i (Nat.zero_add i).symm (.inl rfl))
  by_cases iv : i < 704
  · exact select .initialHash (i - 640) (by cases windows <;> change i - 640 < 64 <;> omega)
      (literalAddress windows base .initialHash (i - 640) i (by simp only; omega) (.inr (.inl rfl)))
  · exact select .blockCount (i - 704) (by cases windows <;> change i - 704 < 8 <;> omega)
      (literalAddress windows base .blockCount (i - 704) i (by simp only; omega) (.inr (.inr rfl)))

end Crypto.Ed25519.PublicKey.ARM64.Rebound
