import Proofs.BlsHashToG2Point.RISCVService

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.RISCV64.Stages

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline (BorrowScope)
open Crypto.BlsG2Uncompress.RISCV64 (Stable linked_stable)
open Crypto.BlsClearCofactor.RISCV64 (Ambient Physical linkedAt)
open Crypto.RISCV64.SailPort (Machine)

variable {l : Layout} {base : Addr} {sc : BorrowScope} {s t start : CPU} {e : List (List Access)}

theorem full_inverse_stable (run : BlsFp2Inverse.RISCV64.FullPath base s e t) : Stable s t := by
  induction run with
  | empty => exact .refl _
  | segment p => exact linked_stable p
  | inverse p => exact BlsG2Uncompress.RISCV64.inverse_stable p
  | append _ _ x y => exact x.trans y

theorem affine_stable (run : BlsG2Affine.RISCV64.Ambient.FullPath start s e t) : Stable s t := by
  induction run with
  | nil => exact .refl _
  | segment p => exact linked_stable p
  | inverse p => exact full_inverse_stable p
  | append _ _ x y => exact x.trans y

theorem psi_stable (run : BlsPsi.RISCV64.FullPath base start s e t) : Stable s t := by
  induction run with
  | nil => exact .refl _
  | segment _ p => exact linked_stable p
  | affine _ p => exact affine_stable p
  | append _ _ x y => exact x.trans y

theorem psi2_stable (run : BlsPsi2.RISCV64.FullPath base start s e t) : Stable s t := by
  induction run with
  | nil => exact .refl _
  | segment _ p => exact linked_stable p
  | affine _ p => exact affine_stable p
  | append _ _ x y => exact x.trans y

theorem arithmetic_stable (run : Crypto.RISCV64.Linked.Replay (linkedAt start) s e t) :
    Stable s t := by
  induction run with
  | nil => exact .refl _
  | @step s t r op events fetched grants tail ih =>
    apply Stable.trans _ ih
    cases op with
    | core op => exact ⟨funext (op.permissions s),op.keeps_read s,fun p => op.protected_cell s p grants⟩
    | _ => exact ⟨rfl,fun _ _ h => h,fun _ _ => rfl⟩

theorem physical_stable {ctx : Ambient sc} {i : Nat} {m n : Machine} {a b : CPU}
    (run : Physical start ctx i m s a e n t b) : Stable s t := by
  induction run with
  | arithmetic p _ _ => exact arithmetic_stable p
  | psi _ p _ => exact psi_stable p
  | psi2 _ p _ => exact psi2_stable p
  | append _ _ x y => exact x.trans y

theorem Service.retained {i : Phase} (path : Service l base sc i s e t) :
    Retained s.mem t.mem := by
  cases path with
  | early r => exact r.retained
  | clear _ _ _ r =>
    obtain ⟨_,_,ret⟩ := r.complete.history
    have st := physical_stable ret.path
    exact ⟨st.permissions,st.keeps_read⟩

#print axioms full_inverse_stable
#print axioms affine_stable
#print axioms psi_stable
#print axioms psi2_stable
#print axioms arithmetic_stable
#print axioms physical_stable
#print axioms Service.retained

end Crypto.BlsHashToG2Point.RISCV64.Stages
