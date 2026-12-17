import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86LengthSteps
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

variable {s u : Cpu} {b : Buffers} {q : Request} {base : BitVec 64}

def firstSize (s : Cpu) := testA (beginLengths s)

theorem firstSize_eq (s : Cpu) : firstSize s = execute (sizeA ++ matchA) s := by
  unfold firstSize testA beginLengths
  rw [← Crypto.Poly1305.X86_64.execute_append,← List.append_assoc,List.take_append_drop]

/-- The second and third header reads occur only after the preceding
comparison falls through to the corresponding instruction address. -/
inductive LengthRoute (base : BitVec 64) (s : Cpu) : Cpu → Prop
  | first (stop : (firstSize s).rip = base + 525#64) : LengthRoute base s (firstSize s)
  | second (pass : (firstSize s).rip = base + 94#64)
      (stop : (testB (firstSize s)).rip = base + 525#64) :
      LengthRoute base s (testB (firstSize s))
  | third (pass : (firstSize s).rip = base + 94#64)
      (again : (testB (firstSize s)).rip = base + 104#64) :
      LengthRoute base s (testC (testB (firstSize s)))

theorem BlockInputs.route (a : BlockInputs s b q) (v : b.Valid q)
    (pc : s.rip = base + 74#64)
    (target : canonical (base + 525#64) = true) :
    ∃ u, LengthRoute base s u ∧ LengthInputs u b q ∧ Unchanged s u ∧
      u.rip = base + if Lengths q then 114#64 else 525#64 := by
  obtain ⟨initial,unchanged,first⟩ := a.begin_lengths
  rw [pc,BitVec.add_assoc] at first
  obtain ⟨ai,ak,ap⟩ := initial.stepA v (by rw [first,BitVec.add_assoc];exact target)
  rw [first,BitVec.add_assoc] at ap
  by_cases hA : q.cellIndices.size = q.n
  · rw [if_pos hA] at ap
    have next : (firstSize s).rip = base + 94#64 := ap
    obtain ⟨bi,bk,bp⟩ := ai.stepB v (by rw [ap,BitVec.add_assoc];exact target)
    rw [ap,BitVec.add_assoc] at bp
    have keep := (unchanged.trans ak).trans bk
    by_cases hB : q.cells.size = q.n
    · rw [if_pos hB] at bp
      have again : (testB (firstSize s)).rip = base + 104#64 := bp
      obtain ⟨ci,ck,cp⟩ := bi.stepC v (by rw [bp,BitVec.add_assoc];exact target)
      rw [bp,BitVec.add_assoc] at cp
      refine ⟨_,.third next again,ci,keep.trans ck,?_⟩
      by_cases hC : q.proofs.size = q.n
      · rw [if_pos hC] at cp
        rw [if_pos (show Lengths q from ⟨hA,hB,hC⟩)]
        exact cp
      · rw [if_neg hC] at cp
        rw [if_neg (show ¬Lengths q from fun h => hC h.2.2)]
        exact cp
    · rw [if_neg hB] at bp
      refine ⟨_,.second next bp,bi,keep,?_⟩
      rw [if_neg (show ¬Lengths q from fun h => hB h.2.1)]
      exact bp
  · rw [if_neg hA] at ap
    refine ⟨_,.first ap,ai,unchanged.trans ak,?_⟩
    rw [if_neg (show ¬Lengths q from fun h => hA h.1)]
    exact ap

#print axioms firstSize_eq
#print axioms BlockInputs.route
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
