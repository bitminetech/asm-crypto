import Proofs.KzgFft.RISCVPhase
import Proofs.KzgFft.MachineLoop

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


structure Joint where
  ctx : Bool → Context
  agreement : Public (ctx false) (ctx true)
  layout : Layout (ctx false).req (ctx false).frame

namespace Joint

abbrev States := Bool → CPU
abbrev Events := List (List Access)

variable (w : Joint)

abbrev req := (w.ctx false).req
abbrev frame := (w.ctx false).frame

theorem req_eq (b : Bool) : (w.ctx b).req = w.req := by
  cases b
  · rfl
  · exact w.agreement.req.symm

theorem stack_eq (b : Bool) : (w.ctx b).frame = w.frame := by
  cases b
  · rfl
  · exact w.agreement.stack.symm

def limit := 100 + Add.cost + Sub.cost + Multiply.cost

def model : Engine w.req w.frame States (List Access) where
  layout := w.layout
  roots := fun b => values w.req.roots (view (w.ctx b).entry) (2^w.req.k)
  memory := fun s b => view (s b)
  holds := fun s p => ∀ b, At (w.ctx b) (s b) p
  path := fun s es t => ∀ b, (w.ctx b).Path (s b) es (t b)
  cost := limit
  append := fun a b z => (a z).append (b z)

variable {w} {s t : States} {op : Field} {z : Cursor} {p : Boundary} {j : Nat}

theorem atBoth (h : w.model.holds s p) (b : Bool) : At (w.ctx b) (s b) p := h b

theorem stable (h : w.model.holds s p) : w.model.Stable s := by
  intro b
  have a := (atBoth h b).running.active.stable
  unfold rootData at a
  rw [w.req_eq b] at a
  exact a

theorem factor (h : w.model.holds s (.phase (.normalize j))) : w.model.Factor s := by
  intro b
  have a := (atBoth h b).data
  simp only [track,Factor,w.stack_eq b,w.req_eq b] at a
  exact a.2

theorem factorAt (h : w.model.Factor s) (b : Bool) : Factor (w.ctx b) (s b) := by
  unfold Factor
  rw [w.req_eq,w.stack_eq]
  exact h b

theorem routed {u v : CPU} {es : Events}
    (a : (w.ctx false).Path (s false) es u)
    (b : (w.ctx true).Path (s true) es v) (cost : es.length ≤ limit) :
    w.model.Step s (fun i => if i then v else u) := by
  refine ⟨es,?_,cost⟩
  intro i
  cases i
  · exact a
  · exact b

theorem cost_bound (op : Field) : 7 + fieldCost op ≤ limit := by
  cases op <;> simp only [fieldCost,limit] <;> omega

theorem call {x y : Bool → Fr} (h : w.model.holds s (beforeCall op z))
    (legal : op.Legal (z.inputs w.req op) w.req.n)
    (args : ∀ b, Inputs w.req w.frame (z.inputs w.req op) op (view (s b)) (x b) (y b)) :
    ∃ t, w.model.Step s t ∧ w.model.holds t (afterCall op z) ∧
      ∀ b, Applied w.req w.frame (z.inputs w.req op) op (view (s b)) (view (t b)) (x b) (y b) := by
  have left := atBoth h false
  have right := atBoth h true
  have e : z.inputs (w.ctx true).req op = z.inputs w.req op := by rw [w.req_eq]
  have b := right.before
  rw [e] at b
  have input : Inputs (w.ctx true).req (w.ctx true).frame (z.inputs w.req op) op
      (view (s true)) (x true) (y true) := by
    rw [w.req_eq,w.stack_eq];exact args true
  obtain ⟨u,v,es,l,r,bound⟩ := step_pair left.before b w.agreement legal (args false) input
  refine ⟨_,routed (w := w) (s := s) l.path r.path (bound.trans (cost_bound op)),?_,?_⟩
  · intro i
    cases i
    · exact l.after legal left
    · have r' : Step (w.ctx true) (s true) v (z.inputs (w.ctx true).req op) op (x true) (y true) es := by
        rw [e]; exact r
      exact r'.after (by rw [w.req_eq];exact legal) right
  · intro i
    cases i
    · exact l.effect
    · have effect := r.effect
      rw [w.req_eq,w.stack_eq] at effect
      exact effect

#print axioms call
end Joint
end Crypto.Kzg.Fft.RISCV64
