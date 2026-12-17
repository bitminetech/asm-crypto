import Proofs.BlsG2Uncompress.RISCVWalk

set_option maxRecDepth 24000
set_option maxHeartbeats 540000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp2Add (Element)
open Crypto.BlsG2Uncompress.ARM64 (readMemoryBytes)

variable {base : Addr} {s t a b u v : CPU} {high : Bool} {events : List (List Access)}


open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun CheckedSailImage)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_pc restricted_read8 restricted_scope restore_replay)
open Crypto.BlsFpSqrt.RISCV64.Standard (restore_poly restore_power)
open Crypto.BlsFpInverse.RISCV64.Standard (restore_enclosing EnclosingSail native_borrowed_enclosing widen_placement)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions within_scope)
open Crypto.ARM64.Imported (canExec_cells_eq read8_of_cell)

variable {sc : BorrowScope} {bytes : List (Array UInt8)}


open Crypto.BlsFp2Sqrt.RISCV64 (Resources Native FullPath powerAt power_product
  codeBytes codeBase clipped)

theorem root_power_code (c : Resources base) (st : Stable c.cpu s) : PowerCode (powerAt base) s := by
  intro sc rights
  constructor
  · intro i hi
    exact rights.exec _ ((Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp
      (st.keeps_exec _ _ (c.placed .power).executable) i hi)
  · intro i hi
    rw [power_product]
    exact rights.exec _ ((Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp
      (st.keeps_exec _ _ (c.placed .multiply).executable) i hi)

theorem restore_root_walk (c : Resources base) (path : Native (clipped c) a events t)
    (eq : a = view sc s) (st : Stable c.cpu s) :
    ∃ out, FullPath base s events out ∧ Walk s events out ∧ t = view sc out ∧
      ∀ p, ¬sc.exclusive p → out.mem.cells p = s.mem.cells p := by
  induction path generalizing s with
  | empty => exact ⟨s, .empty _, .nil _, eq, fun _ _ => rfl⟩
  | @segment i a b ev _ _ checked path =>
    obtain ⟨out, replay, seen, frame⟩ := restore_replay path s eq
    have image : TextImage (codeBytes i) (codeBase base i) c.cpu :=
      ⟨c.encoded i, (c.placed i).executable⟩
    exact ⟨out, .segment replay, .scalar (image.advance st) checked replay, seen, frame⟩
  | power _ step =>
    obtain ⟨out, replay, seen, frame⟩ := restore_power step s eq
    exact ⟨out, .power replay, .power (root_power_code c st) replay, seen, frame⟩
  | inverse _ _ _ step =>
    obtain ⟨out, replay, seen, frame⟩ := lift_inverse step eq
    exact ⟨out, .inverse replay.full, .inverse replay, seen, frame⟩
  | append _ _ first last =>
    obtain ⟨mid, before, p, initial, prior⟩ := first eq st
    obtain ⟨out, after, q, seen, frame⟩ := last initial (st.trans p.stable)
    exact ⟨out, .append before after, p.append q, seen, fun p h => (frame p h).trans (prior p h)⟩

#print axioms root_power_code
#print axioms restore_root_walk

end Crypto.BlsG2Uncompress.RISCV64
