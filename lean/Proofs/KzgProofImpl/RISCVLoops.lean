import Proofs.KzgProofImpl.Complete
import Proofs.KzgProofImpl.RISCVRewind

set_option autoImplicit false
namespace Crypto.Kzg.ProofImpl.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)


open EthLib.Cryptography.Kzg (computeQuotientEvalWithinDomain)
variable {c d : Context} {s t u v : CPU} {i : Nat} {es fs : List (List Access)}
  {x y z w a b x' y' : Fr} {poly poly' ws xs xs' vs : List Fr}


variable {side : Bool} {L : Loop} {hist : List (List Access)}


def loopCost (L : Loop) (c : Context) :=
  (4096 * (factorCost + 5) + batchCost c + 1) + 4096 * (writeCost L + 5)

structure Loops (L : Loop) (side : Bool) (hist : List (List Access)) (c : Context) (s t : CPU) (z y : Fr)
    (poly ws : List Fr) (es : List (List Access)) : Prop where
  safe : L.safe side c (hist ++ es) t
  after : AtIndex c t 4096 (tickOut true)
  effect : ∃ m n k, Filled c.req z y (view s) m 0 poly ws ∧
    Inverted c.req c.count m n ∧ Still c.req n k ∧
    Divided c.req z y poly k (view t) 0 ws (shift y poly) (reciprocals z ws)

theorem fill_all (same : Public c d)
    (h : AtIndex c s 0 (startPC .shift)) (g : AtIndex d t 0 (startPC .shift))
    (l : Pending c.req z y (view s) 0 poly ws) (r : Pending d.req z y' (view t) 0 poly' ws) :
    ∃ u v es, Factors c s u 0 z y poly ws es ∧ Factors d t v 0 z y' poly' ws es ∧
      es.length ≤ 4096 * (factorCost + 5) := by
  have ll := l.count
  have rl := r.count
  have size := l.size
  obtain ⟨p,ps,rfl⟩ := List.exists_cons_of_ne_nil (show poly ≠ [] by intro e;rw [e,List.length_nil] at ll;omega)
  obtain ⟨q,qs,rfl⟩ := List.exists_cons_of_ne_nil (show poly' ≠ [] by intro e;rw [e,List.length_nil] at rl;omega)
  obtain ⟨w,ws,rfl⟩ := List.exists_cons_of_ne_nil (show ws ≠ [] by intro e;rw [e,List.length_nil] at size;omega)
  rw [Nat.zero_add,List.length_cons] at size
  simpa only [size] using fill_pair h g same l r

theorem divide_all (handles : Handles L c d) (same : Public c d)
    (a₀ : L.safe false c hist s) (b₀ : L.safe true d hist t)
    (h : AtIndex c s 0 scanAt) (g : AtIndex d t 0 scanAt)
    (l : Entries c.req z y poly (view s) 0 ws xs vs)
    (r : Entries d.req z y' poly' (view t) 0 ws xs' vs) :
    ∃ u v es, Quotients L false hist c s u 0 z y poly ws xs vs es ∧
      Quotients L true hist d t v 0 z y' poly' ws xs' vs es ∧
      es.length ≤ 4096 * (writeCost L + 5) := by
  have ls := l.shifted
  have rs := r.shifted
  have iv := l.inv
  have len := l.count
  obtain ⟨_,_,rfl⟩ := List.exists_cons_of_ne_nil (show xs ≠ [] by intro e;rw [e,List.length_nil] at ls;omega)
  obtain ⟨_,_,rfl⟩ := List.exists_cons_of_ne_nil (show xs' ≠ [] by intro e;rw [e,List.length_nil] at rs;omega)
  obtain ⟨_,_,rfl⟩ := List.exists_cons_of_ne_nil (show vs ≠ [] by intro e;rw [e,List.length_nil] at iv;omega)
  obtain ⟨_,_,rfl⟩ := List.exists_cons_of_ne_nil (show ws ≠ [] by intro e;rw [e,List.length_nil] at len;omega)
  rw [Nat.zero_add,List.length_cons] at len
  simpa only [len] using divide_pair handles same a₀ b₀ h g l r

theorem loops_pair (handles : Handles L c d) (same : Public c d)
    (a₀ : L.safe false c hist s) (b₀ : L.safe true d hist t)
    (h : AtIndex c s 0 (startPC .shift)) (g : AtIndex d t 0 (startPC .shift))
    (l : Pending c.req z y (view s) 0 poly ws) (r : Pending d.req z y' (view t) 0 poly' ws) :
    ∃ u v es, Loops L false hist c s u z y poly ws es ∧ Loops L true hist d t v z y' poly' ws es ∧
      es.length ≤ loopCost L c := by
  obtain ⟨_,_,e,left,right,m⟩ := fill_all same h g l r
  obtain ⟨_,_,f,p,q,n⟩ := invert_pair left.after right.after same
    (by simpa only [Nat.zero_add] using l.size) (by simpa only [Nat.zero_add] using l.count)
    (by simpa only [Nat.zero_add] using r.count) left.effect right.effect
  obtain ⟨_,_,j,u,v,o⟩ := rewind_pair (b := true) ⟨p.running,p.pc⟩ ⟨q.running,q.pc⟩ same
  obtain ⟨_,la,lb⟩ := p.effect
  obtain ⟨_,ra,rb⟩ := q.effect
  have ol := h.running.active.ready.layout
  have orr := g.running.active.ready.layout
  have sl := Still.of_stack ol u.stable
  have sr := Still.of_stack orr v.stable
  have pl := (left.path.append p.path).append u.path
  have pr := (right.path.append q.path).append v.path
  have ok := L.keep a₀ pl ((left.frame.trans p.frame).trans (.stack u.stable))
  have ok' := L.keep b₀ pr ((right.frame.trans q.frame).trans (.stack v.stable))
  obtain ⟨x,y,k,a,b,z⟩ := divide_all handles same ok ok' u.after v.after
    ((l.entries la lb ol.valid).still ol.valid sl) ((r.entries ra rb orr.valid).still orr.valid sr)
  refine ⟨x,y,((e ++ f) ++ j) ++ k,⟨by simpa only [List.append_assoc] using a.safe,a.after,_,_,_,la,lb,sl,a.effect⟩,
    ⟨by simpa only [List.append_assoc] using b.safe,b.after,_,_,_,ra,rb,sr,b.effect⟩,?_⟩
  simp only [List.length_append,loopCost]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add m n) o) z

#print axioms loops_pair
end Crypto.Kzg.ProofImpl.RISCV64
