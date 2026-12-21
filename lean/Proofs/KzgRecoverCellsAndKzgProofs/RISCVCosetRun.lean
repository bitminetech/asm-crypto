import Proofs.KzgRecoverCellsAndKzgProofs.RISCVCosetFrame

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Cosets
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Crypto.Kzg.CosetFft.RISCV64
open Crypto.Kzg.ComputeCells.RISCV64 (Holds)
open Transform (Back)
variable {base p : Address} {s u t : CPU} {tick : Nat} {es : Trace}
  {a b : Call base}


open Classical in
noncomputable def returned (base : Address) (s t : CPU) : CPU :=
  t.write ⟨fun p => if (scope base s).exclusive p then t.mem.cells p else s.mem.cells p⟩

theorem owned (h : (scope base s).exclusive p) :
    (returned base s t).mem.cells p = t.mem.cells p := by
  simp only [returned,Crypto.RISCV64.CPU.write,if_pos h]

theorem outside (h : ¬(scope base s).exclusive p) :
    (returned base s t).mem.cells p = s.mem.cells p := by
  simp only [returned,Crypto.RISCV64.CPU.write,if_neg h]

structure Run (a : Call base) (es : Trace) (t : CPU) : Prop where
  native : ∃ env : Environment base a.cpu, ∃ final, Verified a env es final ∧ t = returned base a.cpu final
  back : Back a.cpu t
  frame : ∀ p, ¬(frame a.cpu).Contains p → ¬(poly a.cpu).Contains p →
    t.mem.cells p = a.cpu.mem.cells p
  output : BatchInverse.words (poly a.cpu) t.mem 0 (args a.cpu).n =
    CosetFft.answer (args a.cpu) a.cpu.mem
  limit : es.length ≤ stepBound a.cpu

theorem collect {env : Environment base a.cpu} (h : Verified a env es t) :
    Run a es (returned base a.cpu t) := by
  have r := h.result
  refine ⟨⟨env,t,h,rfl⟩,?_,fun _ hf hp => outside (fun hit => hit.elim hf hp),?_,h.limit⟩
  · exact ⟨r.link,r.stack,r.saved 2,r.saved 3,r.saved 4,r.saved 5,r.saved 6,r.saved 7,r.saved 8,
      r.saved 9,r.saved 10,r.saved 11⟩
  · refine Eq.trans ?_ r.value
    apply BatchInverse.words_same a.ready.valid.state 0 _ (by rw [Nat.zero_add];exact Nat.le_refl _)
    intro j _ hj q hq
    exact owned (.inr (a.ready.valid.dataSlot (by simpa using hj) q hq))

theorem run {env : Environment base a.cpu} (h : Verified a env es t) (hold : ∀ p, Holds env.schedule p) :
    Run a es t := by
  have eq : (returned base a.cpu t).mem.cells = t.mem.cells := by
    funext q
    by_cases hq : (scope base a.cpu).exclusive q
    · exact owned hq
    · exact (outside hq).trans (frame_eq h (hold q) hq).symm
  have same : returned base a.cpu t = t := by
    exact congrArg (fun cells => t.write ⟨cells⟩) eq
  exact same ▸ collect h

theorem pair (pub : PublicCall a b)
    (ea : Environment base a.cpu) (eb : Environment base b.cpu)
    (left : ∀ p, Holds ea.schedule p) (right : ∀ p, Holds eb.schedule p) :
    ∃ es m n, Run a es m ∧ Run b es n := by
  obtain ⟨es,m,n,f,g⟩ := paired_scheduled (a := a) (b := b)
    ea eb pub
  exact ⟨_,_,_,run f left,run g right⟩

def cost := 44 + ShiftVals.RISCV64.stepBound 8192 + Fft.RISCV64.instructionBound 13

theorem limit (h : Run a es t) (size : (args a.cpu).n = 8192) (k : degree a.cpu = 13) :
    es.length ≤ cost := by
  apply h.limit.trans
  unfold cost stepBound bound
  rw [size,k]
  cases backward a.cpu <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,if_false,if_true]
  · exact Nat.le_refl _
  · rw [Nat.add_right_comm]

#print axioms owned
#print axioms outside
#print axioms collect
#print axioms run
#print axioms pair
#print axioms limit
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Cosets
