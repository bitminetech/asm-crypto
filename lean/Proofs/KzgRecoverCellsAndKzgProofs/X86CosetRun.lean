import Proofs.KzgRecoverCellsAndKzgProofs.X86CosetFrame
import Proofs.KzgVerifyBlobKzgProofBatch.X86EncodeSerial

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Cosets
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Crypto.Kzg.CosetFft.X86_64
open Crypto.Kzg.ComputeCells.X86_64 (Holds)
open Transform (Back)
open Crypto.X86_64 (byteView)
variable {profile : Profile} {base p : Address} {s u t : Cpu} {tick : Nat} {es : Trace}
  {a b : Call profile base}

open Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.EncodeArgs (stationary)

structure Run (a : Call profile base) (es : Trace) (t : Cpu) : Prop where
  native : ∃ env : Environment a.ready, (∀ p, Holds env p) ∧ Verified a env es t
  back : Back a.cpu t
  frame : ∀ p, ¬(frame a.cpu).Contains p → ¬(poly a.cpu).Contains p →
    (byteView t.mem).cells p = (byteView a.cpu.mem).cells p
  output : BatchInverse.words (poly a.cpu) (byteView t.mem) 0 (args a.cpu).n =
    CosetFft.answer (args a.cpu) (byteView a.cpu.mem)
  limit : es.length ≤ stepBound a.cpu

theorem run {env : Environment a.ready} (h : Verified a env es t) (hold : ∀ p, Holds env p) :
    Run a es t := by
  have r := h.result
  refine ⟨⟨env,hold,h⟩,?_,?_,r.value,h.limit⟩
  · exact ⟨r.link,r.stack,r.live,r.saved 0,r.saved 1,r.saved 2,r.saved 3,r.saved 4,r.saved 5⟩
  · intro q hf hp
    have eq := frame_eq h (hold q) (fun hit => hit.elim hf hp)
    exact Evaluate.X86_64.same_cells eq

theorem pair (pub : PublicCall a b) :
    ∃ es m n, Run a es m ∧ Run b es n := by
  obtain ⟨es,m,n,f,g⟩ := paired_scheduled (a := a) (b := b)
    (stationary _) (stationary _) pub
  exact ⟨_,_,_,run f (fun _ _ _ => rfl),run g (fun _ _ _ => rfl)⟩

def cost := (16 + 5 + 9) + ShiftVals.X86_64.stepBound 8192 + Fft.X86_64.instructionBound 13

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
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Cosets
