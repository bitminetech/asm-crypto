import Proofs.KzgQuotientInDomain.RISCVTick

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain.RISCV64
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
variable {es : List (List Access)} {z w : Fr} {ws : List Fr}

structure Round (c : Context) (s t : CPU) (i : Nat) (z w : Fr) (es : List (List Access)) : Prop where
  path : c.Path s es t
  effect : FactorStep c.req z w (view s) (view t) i
  after : AtIndex c t (i+1) (destination false i)

theorem round_pair (h : AtIndex c s i (startPC .sub)) (g : AtIndex d t i (startPC .sub))
    (same : Public c d) (l : Pending c.req z (view s) i (w::ws))
    (r : Pending d.req z (view t) i (w::ws)) :
    ∃ u v es, Round c s u i z w es ∧ Round d t v i z w es ∧ es.length ≤ factorCost + 5 := by
  obtain ⟨_,_,e,p,q,m⟩ := factor_pair h g same l.index l r
  obtain ⟨u,v,f,j,k,n⟩ := tick_pair (b := false) p.after q.after same l.index
  exact ⟨u,v,e ++ f,
    ⟨p.path.append j.path,p.effect.tick h.running.active.ready.layout l.index j.stable,j.after⟩,
    ⟨q.path.append k.path,q.effect.tick g.running.active.ready.layout r.index k.stable,k.after⟩,
    by rw [List.length_append];exact Nat.add_le_add m n⟩

structure Factors (c : Context) (s t : CPU) (i : Nat) (z : Fr) (ws : List Fr)
    (es : List (List Access)) : Prop where
  path : c.Path s es t
  effect : Filled c.req z (view s) (view t) i ws
  after : AtIndex c t 4096 (startPC .batch)

theorem fill_pair (h : AtIndex c s i (startPC .sub)) (g : AtIndex d t i (startPC .sub))
    (same : Public c d) (l : Pending c.req z (view s) i (w::ws))
    (r : Pending d.req z (view t) i (w::ws)) :
    ∃ u v es, Factors c s u i z (w::ws) es ∧ Factors d t v i z (w::ws) es ∧
      es.length ≤ (ws.length+1) * (factorCost + 5) := by
  induction ws generalizing w s t i with
  | nil =>
    obtain ⟨u,v,e,p,q,n⟩ := round_pair h g same l r
    have eq : i+1 = 4096 := l.length
    have last : destination false i = startPC .batch := by rw [destination,eq]; rfl
    have pa := p.after
    have qa := q.after
    rw [eq,last] at pa qa
    exact ⟨u,v,e,⟨p.path,(Filled.nil _ _ _ _).cons p.effect,pa⟩,
      ⟨q.path,(Filled.nil _ _ _ _).cons q.effect,qa⟩,by rw [List.length_nil,Nat.zero_add,Nat.one_mul];exact n⟩
  | cons w' ws ih =>
    obtain ⟨_,_,e,p,q,m⟩ := round_pair h g same l r
    have a := l.next h.running.active.ready.layout.valid p.effect
    have b := r.next g.running.active.ready.layout.valid q.effect
    have cont : destination false i = startPC .sub := by rw [destination,if_pos a.index]; rfl
    have pa := p.after
    have qa := q.after
    rw [cont] at pa qa
    obtain ⟨u,v,f,j,k,n⟩ := ih pa qa a b
    refine ⟨u,v,e ++ f,⟨p.path.append j.path,j.effect.cons p.effect,j.after⟩,
      ⟨q.path.append k.path,k.effect.cons q.effect,k.after⟩,?_⟩
    rw [List.length_append,List.length_cons,Nat.succ_mul (ws.length + 1),Nat.add_comm e.length]
    exact Nat.add_le_add n m

end Crypto.Kzg.QuotientInDomain.RISCV64
