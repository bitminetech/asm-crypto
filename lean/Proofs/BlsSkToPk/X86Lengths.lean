import Proofs.BlsSkToPk.X86Finish
namespace Crypto.BlsSkToPk.X86_64
open X86 Crypto.Baseline
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace parent_trace_length)
set_option maxRecDepth 24000
set_option maxHeartbeats 4500000

theorem lens : capture.length = 11 ∧ generatorSetup.length = 3 ∧ generatorCopy.length = 48 ∧
    oneSetup.length = 2 ∧ oneCopy.length = 12 ∧ mulArgs.length = 3 ∧ compressArgs.length = 2 ∧
    success.length = 1 ∧ restore.length = 8 := by decide +kernel

theorem decision_length (base : Val) (s : Cpu) :
    (decisionTrace base s).length = if accepted (key s) then 42 else 38 := by
  unfold decisionTrace parseTrace launchTrace
  simp only [List.length_append,parent_trace_length,lens.1]
  cases accepted (key s) <;> rfl

theorem prefix_length (base : Val) (s : Cpu) (ok : accepted (key s) = true) :
    (prefixTrace base s).length = 111 := by
  obtain ⟨_,a,b,c,d,e,_⟩ := lens
  simp only [prefixTrace,mulTrace,prepareTrace,generatorTrace,oneTrace,List.length_append,
    parent_trace_length,decision_length,ok,a,b,c,d,e]
  rfl

theorem restore_length (t : Cpu) : (parentTrace restore t).length = 8 :=
  (parent_trace_length _ _).trans lens.2.2.2.2.2.2.2.2
theorem success_length (t : Cpu) : (parentTrace success t).length = 1 :=
  (parent_trace_length _ _).trans lens.2.2.2.2.2.2.2.1
theorem compress_length (t : Cpu) : (compressTrace t).length = 3 := by
  rw [compressTrace,List.length_append,parent_trace_length,lens.2.2.2.2.2.2.1];rfl

end Crypto.BlsSkToPk.X86_64
