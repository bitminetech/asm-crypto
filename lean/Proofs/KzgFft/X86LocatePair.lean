import Proofs.KzgFft.X86Butterfly

set_option autoImplicit false
namespace Crypto.Kzg.Fft.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 4200000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (step_add_operand DataGrants)
open Crypto.X86_64 (DataByte)
set_option linter.unusedSimpArgs false


set_option maxHeartbeats 3200000
variable {c : Context} {s t : Cpu}

open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.BatchInverse (Stored stored_limbs)

namespace Joint

variable {w : Joint} {s t : States}

theorem paired {events : Bool → Events} {n : Nat} (eq : events false = events true)
    (path : ∀ b, (w.ctx b).Path (s b) (events b) (t b)) (cost : (events false).length ≤ n) :
    ∃ es, w.model.path s es t ∧ es.length ≤ n := by
  refine ⟨events false,?_,cost⟩
  intro b
  cases b
  · exact path false
  · rw [eq];exact path true

theorem bounded {n : Nat} (le : n ≤ 100) (steps : ∃ es, w.model.path s es t ∧ es.length ≤ n) :
    w.model.Step s t := by
  obtain ⟨es,p,cost⟩ := steps
  exact ⟨es,p,cost.trans (le.trans short)⟩

attribute [local irreducible] compute direct
theorem locate {d m j : Nat} (total : 2^w.req.k = m*(2*2^d)) (hj : j < m*2^d)
    (h : w.model.holds s (.phase (.butterfly d m j))) :
    ∃ t, w.model.Step s t ∧ w.model.holds t (.args .mul ⟨d,m,j⟩) ∧ w.model.Local s t ∧ w.model.Stable t := by
  let u := fun b => compute (s b)
  let v := fun b => direct (w.ctx b) (u b)
  have b (i : Bool) := atBoth h i
  have a (i : Bool) := computing (b i) (by rw [w.req_eq];exact total) hj
  have z (i : Bool) := directing (a i).1
  have done : w.model.holds v (.args .mul ⟨d,m,j⟩) := fun i => (z i).1
  refine ⟨v,?_,done,?_,stable done⟩
  · obtain ⟨eq,cost⟩ := index_trace (b false).running (b true).running
      (by rw [(b false).pc,(b true).pc,w.agreement.base])
      (by rw [(b false).running.regs.stack,(b true).running.regs.stack,w.agreement.stack])
    obtain ⟨es,p,c1⟩ := paired (w := w) (s := s) (t := u) (events := fun i => parentTrace indices (s i))
      eq (fun i => (a i).2.1) cost
    obtain ⟨eq2,cost2⟩ := turn_trace (a false).1.running (a true).1.running (a false).1.pc (a true).1.pc
      w.agreement.base (by rw [w.agreement.req])
    obtain ⟨fs,q,c2⟩ := paired (w := w) (s := u) (t := v)
      (events := fun i => turnEvents (w.ctx i).req.inverse (u i)) eq2 (fun i => (z i).2.1) cost2
    refine ⟨_,w.model.append p q,?_⟩
    rw [List.length_append]
    exact (Nat.add_le_add c1 c2).trans ((by decide : 24+7 ≤ 100).trans short)
  · intro i
    have out := (a i).2.2
    rw [w.stack_eq] at out
    change Outside w.frame.area (view (s i)) (view (direct (w.ctx i) (compute (s i))))
    unfold view
    rw [(z i).2.2]
    exact out

#print axioms locate
end Joint
end Crypto.Kzg.Fft.X86_64
