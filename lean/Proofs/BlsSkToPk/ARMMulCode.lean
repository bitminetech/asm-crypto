import Proofs.BlsG1Uncompress.ARMLocalMemory
import Proofs.BlsSkToPk.ARMMulEntry

namespace Crypto.BlsSkToPk.ARM64
open Arm64 (State)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsG1Mul.ARM64.Standard (EntryCode outerStack doubleBase addBase AmbientCall inputPoint scalarValue)
open Crypto.BlsFp2Inverse.ARM64 (keeps_read)
open Crypto.BlsG1Uncompress.ARM64 (words_of_same_cells word_of_same_cells)

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

variable {base : Address} {s t : State}

theorem mul_code (r : Resources base s) (h : AtMul base s t)
    (path : LinkedExecution (imageAt base) s (mulTrace base s) t) :
    EntryCode (mulBase base) t := by
  have c := r.mulCode
  have same (p : Address) (x : staticMember (mulBase base) p) :
      t.mem.cells p = s.mem.cells p := h.outside r p (fun hit => r.mulAway p hit x)
  have stack : outerStack t = outerStack {s with sp := (layoutAt s).low} := by
    rw [outerStack,h.stack];rfl
  refine ⟨fun i => path.keeps_code (c.doubleLoaded i),c.doubleValid,by rw [stack];exact c.doubleAway,
    c.doublePoolValid,by rw [stack];exact c.doublePoolAway,
    fun i p x => keeps_read path p 1 (c.doublePoolRead i p x),?_,?_,
    fun i => path.keeps_code (c.addLoaded i),c.addValid,by rw [stack];exact c.addAway,
    c.addPoolValid,by rw [stack];exact c.addPoolAway,
    fun i p x => keeps_read path p 1 (c.addPoolRead i p x),?_,?_,
    c.oneValid,by rw [stack];exact c.oneAway,fun p x => keeps_read path p 1 (c.oneRead p x),?_⟩
  · intro i
    exact (words_of_same_cells _ (c.doublePoolValid i) (by cases i <;> simp [BlsG1Double.Standard.ARM64.constantPool,BlsG1Add.Standard.ARM64.constantPool])
      (fun p x => same p (.inr (.inr (.inr (.inr (.inl ⟨i,x⟩))))))).trans (c.doubleModulus i)
  · exact (word_of_same_cells _ (c.doublePoolValid .mul) 48 (by change 48+8 ≤ 56;decide)
      (fun p x => same p (.inr (.inr (.inr (.inr (.inl ⟨.mul,x⟩))))))).trans c.doubleInverse
  · intro i
    exact (words_of_same_cells _ (c.addPoolValid i) (by cases i <;> simp [BlsG1Double.Standard.ARM64.constantPool,BlsG1Add.Standard.ARM64.constantPool])
      (fun p x => same p (.inr (.inr (.inr (.inr (.inr (.inl ⟨i,x⟩)))))))).trans (c.addModulus i)
  · exact (word_of_same_cells _ (c.addPoolValid .mul) 48 (by change 48+8 ≤ 56;decide)
      (fun p x => same p (.inr (.inr (.inr (.inr (.inr (.inl ⟨.mul,x⟩)))))))).trans c.addInverse
  · have eq := words_of_same_cells _ c.oneValid (by change 48 ≤ 48; decide)
      (fun p x => same p (.inr (.inr (.inr (.inr (.inr (.inr x)))))))
    rw [eq]
    exact c.one

theorem AtMul.inputs (h : AtMul base s t) :
    inputPoint t = generator ∧ scalarValue t = Crypto.BlsSecretKey.keyValue (key s) := by
  rw [inputPoint,scalarValue,h.point,h.scalar]
  exact ⟨h.memory.arguments.2.1,h.memory.scalar⟩

def mulCaller (r : Resources base s) (h : AtMul base s t)
    (path : LinkedExecution (imageAt base) s (mulTrace base s) t) : AmbientCall (mulBase base) where
  cpu := t
  pc := h.pc
  loaded := path.keeps_code r.mulLoaded
  live := h.live
  aligned := h.aligned r
  memory := mul_memory r h path
  code := mul_code r h path
  canonical := by rw [h.point];exact h.memory.arguments.1
  curve := by rw [h.inputs.1];exact .inr generator_curve

end Crypto.BlsSkToPk.ARM64
