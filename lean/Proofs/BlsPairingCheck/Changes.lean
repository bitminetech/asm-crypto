import Proofs.BlsPairingCheck.Ranges
import Proofs.BlsPairingCheck.Scan

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsPairingCheck

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.BlsMillerLoop (Within Unchanged Pairs Acc Stack aligned_plus)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

open Crypto.BlsMillerLoop (record)
open Crypto.BlsFp6Neg (readFp2 fp2_bytes_agree)

def Effect (output stack : Region) (m n : Arm64.Memory) :=
  ∀ p, ¬output.Contains p → ¬stack.Contains p → n.cells p = m.cells p

variable {l : Layout} {s : Region} {m n : Arm64.Memory} {i j k : Nat} {a : Word}

variable {u : Arm64.Memory} {d f o : Region} {x : Pair}

theorem Effect.expand (h : Effect d f m n) (out : Within d o) (stack : Within f s) :
    Effect o s m n :=
  fun p no nf => h p (fun hit => no (out p hit)) (fun hit => nf (stack p hit))

theorem Effect.keeps (h : Effect d s m n) (out : Within d l.scratch) : Keeps l s m n :=
  fun p no => h p (fun hit => no (.inl (out p hit))) (fun hit => no (.inr hit))

theorem Effect.unchanged (h : Effect d s m n) (out : o.Disjoint d) (stable : s.Disjoint o) :
    Unchanged m n o :=
  fun p hit => h p (fun w => out p ⟨hit,w⟩) (fun w => stable p ⟨w,hit⟩)

theorem Frame.g1_in_row (v : Frame l s) (hk : k < 4) :
    Within (l.g1Dest k) (record (l.row k)) :=
  slice_inside (record (l.row k)) 192 96 (v.row hk) (by change _ ≤ 576;decide) (by decide)

theorem Layout.g2_in_row (l : Layout) (k : Nat) :
    Within (l.g2Dest k) (record (l.row k)) :=
  fun _ hit => ⟨hit.1,Nat.lt_of_lt_of_le hit.2 (Nat.add_le_add_left (by decide : 192 ≤ 576) _)⟩

theorem Effect.g1_packed (h : Effect (l.g1Dest k) s m n) (v : Frame l s) (hk : k < 4) :
    Packed l s k m n :=
  h.expand (v.g1_in_row hk) (fun _ z => z)

theorem Effect.g2_packed (h : Effect (l.g2Dest k) s m n) : Packed l s k m n :=
  h.expand (l.g2_in_row k) (fun _ z => z)

theorem Packed.trans (h : Packed l s k m n) (t : Packed l s k n u) : Packed l s k m u :=
  fun p no nf => (t p no nf).trans (h p no nf)

theorem G2Result.keep (h : G2Result m a x) (fit : (⟨a,192⟩ : Region).Valid)
    (same : Unchanged m n ⟨a,192⟩) : G2Result n a x := by
  have half (off : Nat) (bound : off + 96 ≤ 192) :
      readFp2 n (a + BitVec.ofNat 64 off) = readFp2 m (a + BitVec.ofNat 64 off) :=
    fp2_bytes_agree n m (slice_valid ⟨a,192⟩ off 96 fit bound (by decide))
      (same.sub (slice_inside ⟨a,192⟩ off 96 fit bound (by decide)))
  have first := half 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 by rfl,BitVec.add_zero] at first
  unfold G2Result
  rw [first,half 96 (by decide)]
  exact h

theorem Effect.keep_g2 (h : Effect (l.g1Dest k) s m n) (v : Frame l s) (hk : k < 4)
    (g : G2Result m (l.row k) x) : G2Result n (l.row k) x :=
  g.keep (v.g2Dest hk).valid (h.unchanged (v.affine_disjoint hk)
    (fun p hit => v.scratchStack p ⟨hit.1,(v.g2Dest hk).inside p hit.2⟩))

theorem Effect.keep_acc (h : Effect l.conjugate s m n) (v : Frame l s) :
    Unchanged m n (record l.work) :=
  h.unchanged v.acc_conjugate (fun p hit => v.scratchStack p ⟨hit.1,l.acc_in p hit.2⟩)

#print axioms Effect.expand
#print axioms Effect.keeps
#print axioms Effect.unchanged
#print axioms Frame.g1_in_row
#print axioms Layout.g2_in_row
#print axioms Effect.g1_packed
#print axioms Effect.g2_packed
#print axioms Packed.trans
#print axioms G2Result.keep
#print axioms Effect.keep_g2
#print axioms Effect.keep_acc

end Crypto.BlsPairingCheck
