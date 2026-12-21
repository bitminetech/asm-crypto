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


structure Run (a : Call base) (es : Trace) (t : CPU) : Prop where
  native : ∃ env : Environment base a.cpu, (∀ p, Holds env.schedule p) ∧ Verified a env es t
  back : Back a.cpu t
  frame : ∀ p, ¬(frame a.cpu).Contains p → ¬(poly a.cpu).Contains p →
    t.mem.cells p = a.cpu.mem.cells p
  output : BatchInverse.words (poly a.cpu) t.mem 0 (args a.cpu).n =
    CosetFft.answer (args a.cpu) a.cpu.mem
  limit : es.length ≤ stepBound a.cpu

theorem run {env : Environment base a.cpu} (h : Verified a env es t) (hold : ∀ p, Holds env.schedule p) :
    Run a es t := by
  have r := h.result
  refine ⟨⟨env,hold,h⟩,?_,?_,r.value,h.limit⟩
  · exact ⟨r.link,r.stack,r.saved 2,r.saved 3,r.saved 4,r.saved 5,r.saved 6,r.saved 7,r.saved 8,
      r.saved 9,r.saved 10,r.saved 11⟩
  · intro q hf hp
    have eq := frame_eq h (hold q) (fun hit => hit.elim hf hp)
    exact eq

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

#print axioms run
#print axioms pair
#print axioms limit
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Cosets
