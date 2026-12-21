import Proofs.KzgRecoverCellsAndKzgProofs.ARMCosetFrame
import Proofs.KzgVerifyBlobKzgProofBatch.ARMEncodeSerial

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Cosets
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Crypto.Kzg.CosetFft.ARM64
open Crypto.Kzg.ComputeCells.ARM64 (Holds)
open Transform (Back)
variable {base p : Address} {s u t : State} {tick : Nat} {es : Trace}
  {a b : Call base}

open Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.EncodeArgs (stationary)

structure Run (a : Call base) (es : Trace) (t : State) : Prop where
  native : ∃ env : Ambient a, (∀ p, Holds env.memory p) ∧ Verified a env es t
  back : Back a.cpu t
  frame : ∀ p, ¬(frame a.cpu).Contains p → ¬(poly a.cpu).Contains p →
    t.mem.cells p = a.cpu.mem.cells p
  output : BatchInverse.words (poly a.cpu) t.mem 0 (args a.cpu).n =
    CosetFft.answer (args a.cpu) a.cpu.mem
  limit : es.length ≤ stepBound a.cpu

theorem run {env : Ambient a} (h : Verified a env es t) (hold : ∀ p, Holds env.memory p) :
    Run a es t := by
  have r := h.result
  refine ⟨⟨env,hold,h⟩,?_,?_,r.value,h.limit⟩
  · have nv := r.abi.nonvolatile
    exact ⟨r.returns,r.abi.stack,r.live,congrFun nv 1,congrFun nv 2,congrFun nv 3,congrFun nv 4,
      congrFun nv 5,congrFun nv 6,congrFun nv 7,congrFun nv 8,congrFun nv 9,congrFun nv 10⟩
  · intro q hf hp
    have eq := frame_eq h (hold q) (fun hit => hit.elim hf hp)
    exact eq

theorem pair (pub : PublicCall a b) :
    ∃ es m n, Run a es m ∧ Run b es n := by
  obtain ⟨es,m,n,f,g⟩ := paired_scheduled (a := a) (b := b)
    ⟨stationary _,0⟩ ⟨stationary _,0⟩ pub
  exact ⟨_,_,_,run f (fun _ _ _ => rfl),run g (fun _ _ _ => rfl)⟩

def cost := 28 + ShiftVals.ARM64.instructionBound 8192 + Fft.ARM64.instructionBound 13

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
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Cosets
