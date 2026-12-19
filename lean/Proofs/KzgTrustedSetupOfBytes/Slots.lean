import Proofs.HMACSHA256.RegionSlice
import Proofs.KzgBitReversal.EthLib

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.TrustedSetupOfBytes

open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.KzgBitReversal (Index reversed reversed_reversed)

def settings (out : Address) : Region := ⟨out,1198368⟩

inductive Position where
  | lagrange (i : Index 12)
  | monomial (i : Fin 4096)
  | second (i : Fin 65)

namespace Position

def rank : Position → Nat
  | .lagrange i => i.val
  | .monomial i => 4096+i.val
  | .second i => 8192+i.val

def offset : Position → Nat
  | .lagrange i => 144*(reversed 12 i).val
  | .monomial i => 589824+144*i.val
  | .second i => 1179648+288*i.val

def width : Position → Nat
  | .lagrange _ | .monomial _ => 144
  | .second _ => 288

def slot (p : Position) (out : Address) : Region := regionSlice (settings out) p.offset p.width

theorem bounds (p : Position) : p.rank < 8257 ∧ p.offset + p.width ≤ 1198368 := by
  cases p with
  | lagrange i =>
    have h : (reversed 12 i).val < 4096 := (reversed 12 i).isLt
    have j : i.val < 4096 := i.isLt
    simp only [rank,offset,width]
    omega
  | monomial i => simp only [rank,offset,width]; omega
  | second i => simp only [rank,offset,width]; omega

theorem apart {p q : Position} (different : p.rank ≠ q.rank) :
    p.offset + p.width ≤ q.offset ∨ q.offset + q.width ≤ p.offset := by
  cases p <;> cases q <;> simp only [rank,offset,width] at *
  · rename_i i j
    have ne : (reversed 12 i).val ≠ (reversed 12 j).val := by
      intro eq
      have same := congrArg (reversed 12) (Fin.ext eq : reversed 12 i = reversed 12 j)
      rw [reversed_reversed,reversed_reversed] at same
      exact different (congrArg Fin.val same)
    omega
  all_goals omega

variable {out : Address}

theorem valid (p : Position) (v : (settings out).Valid) : (p.slot out).Valid :=
  regionSlice_valid _ _ _ v p.bounds.2

theorem inside (p : Position) (v : (settings out).Valid) :
    ∀ x, (p.slot out).Contains x → (settings out).Contains x :=
  regionSlice_inside _ _ _ v p.bounds.2

theorem disjoint {p q : Position} (v : (settings out).Valid) (ne : p.rank ≠ q.rank) :
    (p.slot out).Disjoint (q.slot out) := by
  rcases apart ne with l | r
  · exact regionSlices_disjoint _ _ _ _ _ v l q.bounds.2
  · exact fun x h => regionSlices_disjoint _ _ _ _ _ v r p.bounds.2 x ⟨h.2,h.1⟩

#print axioms bounds
#print axioms apart
#print axioms valid
#print axioms inside
#print axioms disjoint

end Position
end Crypto.Kzg.TrustedSetupOfBytes
