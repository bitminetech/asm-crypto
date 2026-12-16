import Proofs.KzgFft.RISCVAdvance

set_option autoImplicit false
namespace Crypto.Kzg.Fft.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.Kzg.Fft.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 4200000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)


attribute [local irreducible] Edge.result Edge.trace
set_option maxHeartbeats 450000
namespace Joint

theorem bothLocal (w : Joint) {s : States} {p q : Boundary} (e : Edge)
    (h : w.model.holds s p) (loc : offset p = e.entry)
    (steps : ∀ b, At (w.ctx b) (e.result (s b)) q ∧
      Outside (w.ctx b).frame.area (view (s b)) (view (e.result (s b)))) :
    ∃ t, w.model.Step s t ∧ w.model.holds t q ∧ w.model.Local s t := by
  refine ⟨fun b => e.result (s b),edge e h loc (fun b => (steps b).1),fun b => (steps b).1,?_⟩
  intro b
  have out := (steps b).2
  rw [w.stack_eq] at out
  exact out

private theorem proof_start (w : Joint) : ∀ {s d m}, w.model.holds s (.phase (.guard d m)) → 0 < m →
    ∃ t, w.model.Step s t ∧ w.model.holds t (.phase (.butterfly d m 0)) ∧ w.model.Local s t := by
    intro s d m h hm
    let u := fun b => Edge.stageGuard.result (s b)
    have a (b : Bool) := start_stage (atBoth h b) hm
    have z (b : Bool) := reset_pair (a b).1
    obtain ⟨es,p,cost⟩ := matched (s := s) (w := w) .stageGuard
      (fun b => (atBoth h b).running) (fun b => (atBoth h b).pc) (fun b => (a b).1.running)
      (by rw [(a false).1.pc,(a true).1.pc,w.agreement.base])
    obtain ⟨fs,q,bound⟩ := matched (s := u) (w := w) .reset
      (fun b => (a b).1.running) (fun b => (a b).1.pc) (fun b => (z b).1.running)
      (by unfold u;rw [(z false).1.pc,(z true).1.pc,w.agreement.base])
    refine ⟨fun b => Edge.reset.result (u b),⟨es++fs,w.model.append p q,?_⟩,fun b => (z b).1,?_⟩
    · rw [List.length_append]
      exact (Nat.add_le_add cost bound).trans (Nat.le_trans (by decide : 8+8 ≤ 100)
        (((Nat.le_add_right 100 Add.cost).trans (Nat.le_add_right _ Sub.cost)).trans (Nat.le_add_right _ Multiply.cost)))
    · intro b
      have out := (a b).2.trans (z b).2
      rw [w.stack_eq] at out
      exact out

private theorem proof_advance (w : Joint) : ∀ {s d m}, w.model.holds s (.phase (.nextStage d m)) →
    ∃ t, w.model.Step s t ∧ w.model.holds t (.phase (.guard (d+1) (m/2))) ∧ w.model.Local s t := by
    intro s d m h
    exact bothLocal w .stageNext h rfl (fun b => advance (atBoth h b))

private theorem proof_finish (w : Joint) : ∀ {s}, w.model.holds s (.phase (.guard w.req.k 0)) →
    ∃ t, w.model.Step s t ∧ w.model.holds t (.phase .mode) ∧ w.model.Local s t := by
    intro s h
    have a (b : Bool) := finish (c := w.ctx b) (s := s b) (by rw [w.req_eq];exact atBoth h b)
    refine ⟨_,edge .stageGuard h rfl (fun b => (a b).1),fun b => (a b).1,?_⟩
    intro b
    have out := (a b).2
    rw [w.stack_eq] at out
    exact out

private theorem proof_forward (w : Joint) : ∀ {s}, w.model.holds s (.phase .mode) → w.req.inverse = false →
    ∃ t, w.model.Step s t ∧ w.model.holds t (.phase .done) ∧ w.model.Local s t := by
    intro s h inv
    have a (b : Bool) := forward (atBoth h b) (by rw [w.req_eq];exact inv)
    refine ⟨_,edge .inverseGuard h rfl (fun b => (a b).1),fun b => (a b).1,?_⟩
    intro b
    have out := (a b).2
    rw [w.stack_eq] at out
    exact out

private theorem proof_next (w : Joint) : ∀ {s c}, w.model.holds s (.latch c) → c.j < w.req.n / 2 →
    ∃ t, w.model.Step s t ∧ w.model.holds t (.phase (nextPair w.req.k c.d c.m c.j)) ∧ w.model.Local s t := by
    intro s z h hj
    have a (b : Bool) := pair_next (atBoth h b) (by rw [w.req_eq];exact hj)
    have done (b : Bool) : At (w.ctx b) (Edge.pairNext.result (s b))
        (.phase (nextPair w.req.k z.d z.m z.j)) := by
      have ok := (a b).1
      rw [w.req_eq] at ok
      exact ok
    refine ⟨_,edge .pairNext h rfl done,done,?_⟩
    intro b
    have out := (a b).2
    rw [w.stack_eq] at out
    exact out

private theorem proof_init (w : Joint) : ∀ {s}, w.model.holds s .initialize → w.model.Factor s →
    ∃ t, w.model.Step s t ∧ w.model.holds t (.phase (.normalize 0)) ∧ w.model.Local s t := by
    intro s h factor
    have a (b : Bool) := Crypto.Kzg.Fft.RISCV64.scale_start (atBoth h b) (factorAt factor b)
    refine ⟨_,edge .scaleStart h rfl (fun b => (a b).1),fun b => (a b).1,?_⟩
    intro b
    have out := (a b).2
    rw [w.stack_eq] at out
    exact out

private theorem proof_scaleNext (w : Joint) : ∀ {s j}, w.model.holds s (.scaleLatch j) → j < w.req.n → w.model.Factor s →
    ∃ t, w.model.Step s t ∧ w.model.holds t (.phase (nextScale w.req.k j)) ∧ w.model.Same s t := by
    intro s j h hj factor
    have a (b : Bool) := scale_next (atBoth h b) (by rw [w.req_eq];exact hj) (factorAt factor b)
    have done (b : Bool) : At (w.ctx b) (Edge.scaleNext.result (s b))
        (.phase (nextScale w.req.k j)) := by
      have ok := (a b).1
      rw [w.req_eq] at ok
      exact ok
    exact ⟨_,edge .scaleNext h rfl done,done,fun b => (a b).2⟩

theorem ordinary (w : Joint) : w.model.Ordinary :=
  ⟨proof_start w,
    proof_advance w,
    proof_finish w,
    proof_forward w,
    proof_next w,
    proof_init w,
    proof_scaleNext w⟩

#print axioms ordinary
end Joint
end Crypto.Kzg.Fft.RISCV64
