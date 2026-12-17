import Proofs.KzgProofImpl.Fill
import Proofs.KzgProofImpl.RISCVTick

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

variable {c d : Context} {s t u v : CPU} {k : Site} {i : Nat} {op : Field} {x y : Fr}
variable {es : List (List Access)} {z w p p' y' : Fr} {ps qs ws : List Fr}

def factorCost := (10 + fieldCost .shift) + (10 + fieldCost .den)

structure Round (c : Context) (s t : CPU) (i : Nat) (z y p w : Fr) (es : List (List Access)) : Prop where
  path : c.Path s es t
  frame : Unchanged c.req c.frame (view s) (view t)
  effect : Row c.req i (view s) (view t) (p-y) (w-z)
  after : AtIndex c t (i+1) (destination false i)

theorem round_pair (h : AtIndex c s i (startPC .shift)) (g : AtIndex d t i (startPC .shift))
    (same : Public c d) (l : Pending c.req z y (view s) i (p::ps) (w::ws))
    (r : Pending d.req z y' (view t) i (p'::qs) (w::ws)) :
    ∃ u v es, Round c s u i z y p w es ∧ Round d t v i z y' p' w es ∧ es.length ≤ factorCost + 5 := by
  have a := h.running.active.ready.layout
  have b := g.running.active.ready.layout
  obtain ⟨_,_,e,hx,gx,m⟩ := step_pair h.begin g.begin same l.index (l.first _) (r.first _)
  have hx' := Store.field a hx.effect
  have gx' := Store.field b gx.effect
  obtain ⟨_,_,f,hd,gd,n⟩ := step_pair hx.next gx.next same l.index
    (l.second _ a.valid hx') (r.second _ b.valid gx')
  obtain ⟨u,v,j,ht,gt,k⟩ := tick_pair (b := false) (i := i)
    ⟨hd.running,hd.pc,hd.indexEq⟩ ⟨gd.running,gd.pc,gd.indexEq⟩ same l.index
  refine ⟨u,v,(e ++ f) ++ j,
    ⟨(hx.path.append hd.path).append ht.path,
      ((Preserved.field a l.index .shift hx.effect).frame.trans
        (Preserved.field a l.index .den hd.effect).frame).trans (.stack ht.stable),
      Row.of_stores a.valid l.index hx' ?_,ht.after⟩,
    ⟨(gx.path.append gd.path).append gt.path,
      ((Preserved.field b r.index .shift gx.effect).frame.trans
        (Preserved.field b r.index .den gd.effect).frame).trans (.stack gt.stable),
      Row.of_stores b.valid r.index gx' ?_,gt.after⟩,?_⟩
  · exact (Store.field a hd.effect).next
      (Crypto.HMACSHA256.regionSlice_valid _ _ _ a.valid.denom (by change 32 * i+32 ≤ 131072; have := l.index; omega)) rfl
      (fun q hit => a.valid.denom_inside q (slot_part l.index a.valid.denom rfl q hit))
      (Still.of_stack a ht.stable)
  · exact (Store.field b gd.effect).next
      (Crypto.HMACSHA256.regionSlice_valid _ _ _ b.valid.denom (by change 32 * i+32 ≤ 131072; have := r.index; omega)) rfl
      (fun q hit => b.valid.denom_inside q (slot_part r.index b.valid.denom rfl q hit))
      (Still.of_stack b gt.stable)
  · rw [List.length_append,List.length_append]
    exact Nat.add_le_add (Nat.add_le_add m n) k

structure Factors (c : Context) (s t : CPU) (i : Nat) (z y : Fr) (ps ws : List Fr)
    (es : List (List Access)) : Prop where
  path : c.Path s es t
  frame : Unchanged c.req c.frame (view s) (view t)
  effect : Filled c.req z y (view s) (view t) i ps ws
  after : AtIndex c t 4096 (startPC .batch)

theorem fill_pair (h : AtIndex c s i (startPC .shift)) (g : AtIndex d t i (startPC .shift))
    (same : Public c d) (l : Pending c.req z y (view s) i (p::ps) (w::ws))
    (r : Pending d.req z y' (view t) i (p'::qs) (w::ws)) :
    ∃ u v es, Factors c s u i z y (p::ps) (w::ws) es ∧ Factors d t v i z y' (p'::qs) (w::ws) es ∧
      es.length ≤ (ws.length+1) * (factorCost + 5) := by
  induction ws generalizing w s t i p p' ps qs with
  | nil =>
    obtain ⟨u,v,e,p,q,n⟩ := round_pair h g same l r
    have eq : i+1 = 4096 := l.size
    have lp := l.count
    have rp := r.count
    simp only [List.length_cons] at lp rp
    have e₁ : ps = [] := List.length_eq_zero_iff.mp (by omega)
    have e₂ : qs = [] := List.length_eq_zero_iff.mp (by omega)
    subst ps qs
    have last : destination false i = startPC .batch := by rw [destination,eq]; rfl
    have pa := p.after
    have qa := q.after
    rw [eq,last] at pa qa
    exact ⟨u,v,e,⟨p.path,p.frame,(Filled.nil _ _ _ _ _).cons p.effect,pa⟩,
      ⟨q.path,q.frame,(Filled.nil _ _ _ _ _).cons q.effect,qa⟩,by rw [List.length_nil,Nat.zero_add,Nat.one_mul];exact n⟩
  | cons w' ws ih =>
    obtain ⟨_,_,e,p,q,m⟩ := round_pair h g same l r
    have a := l.next h.running.active.ready.layout.valid p.effect
    have b := r.next g.running.active.ready.layout.valid q.effect
    have la := a.count
    have lb := b.count
    have lw := a.size
    simp only [List.length_cons] at lw
    obtain ⟨_,_,rfl⟩ := List.exists_cons_of_ne_nil (show ps ≠ [] by intro eq; rw [eq,List.length_nil] at la;omega)
    obtain ⟨_,_,rfl⟩ := List.exists_cons_of_ne_nil (show qs ≠ [] by intro eq; rw [eq,List.length_nil] at lb;omega)
    have cont : destination false i = startPC .shift := by rw [destination,if_pos a.index]; rfl
    have pa := p.after
    have qa := q.after
    rw [cont] at pa qa
    obtain ⟨u,v,f,j,k,n⟩ := ih pa qa a b
    refine ⟨u,v,e ++ f,⟨p.path.append j.path,p.frame.trans j.frame,j.effect.cons p.effect,j.after⟩,
      ⟨q.path.append k.path,q.frame.trans k.frame,k.effect.cons q.effect,k.after⟩,?_⟩
    rw [List.length_append,List.length_cons,Nat.succ_mul (ws.length + 1),Nat.add_comm e.length]
    exact Nat.add_le_add n m

end Crypto.Kzg.ProofImpl.RISCV64
