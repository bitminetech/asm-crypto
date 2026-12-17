import Proofs.KzgProofImpl.RISCVChoice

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

structure Cycle (L : Loop) (side : Bool) (hist : List (List Access)) (c : Context) (s t : CPU) (i : Nat) (b : Fr) (es : List (List Access)) : Prop where
  safe : L.safe side c (hist ++ es) t
  effect : Store c.req (slot c.req.quotient i) (view s) (view t) b
  after : AtIndex c t (i+1) (destination true i)

theorem Wrote.cycle (p : Wrote L side hist c s t i x es) (q : Ticked c t u i true fs) (hi : i < 4096) :
    Cycle L side hist c s u i x (es ++ fs) := by
  have l := p.after.running.active.ready.layout
  exact ⟨by simpa only [List.append_assoc] using L.keep p.safe q.path (.stack q.stable),
    p.effect.step hi l.valid.quotient rfl l.valid.quotient_inside (.of_stack l q.stable),q.after⟩

theorem cycle_pair (handles : Handles L c d) (same : Public c d)
    (a₀ : L.safe false c hist s) (b₀ : L.safe true d hist t)
    (h : AtIndex c s i scanAt) (g : AtIndex d t i scanAt)
    (l : Entries c.req z y poly (view s) i (w::ws) (x::xs) (a::vs))
    (r : Entries d.req z y' poly' (view t) i (w::ws) (x'::xs') (a::vs)) :
    ∃ u v es, Cycle L false hist c s u i (choose z y poly (w,x,a)) es ∧
      Cycle L true hist d t v i (choose z y' poly' (w,x',a)) es ∧ es.length ≤ writeCost L + 5 := by
  obtain ⟨_,_,e,p,q,n⟩ := write_pair handles same a₀ b₀ h g l r
  obtain ⟨_,_,f,j,k,m⟩ := tick_pair p.after q.after same l.index
  exact ⟨_,_,_,p.cycle j l.index,q.cycle k r.index,by rw [List.length_append];exact Nat.add_le_add n m⟩

structure Quotients (L : Loop) (side : Bool) (hist : List (List Access)) (c : Context) (s t : CPU) (i : Nat)
    (z y : Fr) (poly ws xs vs : List Fr) (es : List (List Access)) : Prop where
  safe : L.safe side c (hist ++ es) t
  effect : Divided c.req z y poly (view s) (view t) i ws xs vs
  after : AtIndex c t 4096 (tickOut true)

theorem divide_pair (handles : Handles L c d) (same : Public c d)
    (a₀ : L.safe false c hist s) (b₀ : L.safe true d hist t)
    (h : AtIndex c s i scanAt) (g : AtIndex d t i scanAt)
    (l : Entries c.req z y poly (view s) i (w::ws) (x::xs) (a::vs))
    (r : Entries d.req z y' poly' (view t) i (w::ws) (x'::xs') (a::vs)) :
    ∃ u v es, Quotients L false hist c s u i z y poly (w::ws) (x::xs) (a::vs) es ∧
      Quotients L true hist d t v i z y' poly' (w::ws) (x'::xs') (a::vs) es ∧
      es.length ≤ (ws.length + 1) * (writeCost L + 5) := by
  induction ws generalizing w x x' a xs xs' vs i s t hist with
  | nil =>
    obtain ⟨u,v,e,p,q,n⟩ := cycle_pair handles same a₀ b₀ h g l r
    have eq : i+1 = 4096 := l.count
    have ls := l.shifted
    have rs := r.shifted
    have is := l.inv
    simp only [List.length_cons] at ls rs is
    have le : xs = [] := List.length_eq_zero_iff.mp (by omega)
    have re : xs' = [] := List.length_eq_zero_iff.mp (by omega)
    have ie : vs = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs xs' vs
    have last : destination true i = tickOut true := by rw [destination,eq];rfl
    have pa := p.after
    have qa := q.after
    rw [eq,last] at pa qa
    exact ⟨u,v,e,
      ⟨p.safe,(Divided.nil _ _ _ _ _ _).cons p.effect h.running.active.ready.layout.valid l.index,pa⟩,
      ⟨q.safe,(Divided.nil _ _ _ _ _ _).cons q.effect g.running.active.ready.layout.valid r.index,qa⟩,
      by rw [List.length_nil,Nat.zero_add,Nat.one_mul];exact n⟩
  | cons w' ws ih =>
    obtain ⟨_,_,e,p,q,m⟩ := cycle_pair handles same a₀ b₀ h g l r
    have ol := h.running.active.ready.layout.valid
    have orr := g.running.active.ready.layout.valid
    have left := l.next ol p.effect
    have right := r.next orr q.effect
    have ls := left.shifted
    have rs := right.shifted
    have is := left.inv
    have len := left.count
    rw [List.length_cons] at len
    obtain ⟨_,_,rfl⟩ := List.exists_cons_of_ne_nil (show xs ≠ [] by intro e;rw [e,List.length_nil] at ls;omega)
    obtain ⟨_,_,rfl⟩ := List.exists_cons_of_ne_nil (show xs' ≠ [] by intro e;rw [e,List.length_nil] at rs;omega)
    obtain ⟨_,_,rfl⟩ := List.exists_cons_of_ne_nil (show vs ≠ [] by intro e;rw [e,List.length_nil] at is;omega)
    have cont : destination true i = scanAt := by rw [destination,if_pos left.index]
    have pa := p.after
    have qa := q.after
    rw [cont] at pa qa
    obtain ⟨u,v,f,j,k,n⟩ := ih p.safe q.safe pa qa left right
    refine ⟨u,v,e ++ f,⟨by simpa only [List.append_assoc] using j.safe,j.effect.cons p.effect ol l.index,j.after⟩,
      ⟨by simpa only [List.append_assoc] using k.safe,k.effect.cons q.effect orr r.index,k.after⟩,?_⟩
    rw [List.length_append,List.length_cons,Nat.succ_mul (ws.length + 1),Nat.add_comm e.length]
    exact Nat.add_le_add n m

#print axioms divide_pair
end Crypto.Kzg.ProofImpl.RISCV64
