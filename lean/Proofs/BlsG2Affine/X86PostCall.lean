import Proofs.BlsG2Affine.X86CopyReplay
import Proofs.BlsG2Affine.X86Short

namespace Crypto.BlsG2Affine.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView savedReg)
open Crypto.BlsFp12Conjugate (copied_outside)

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

theorem append_copy {base : Val} {c : Invocation base} {s t : Cpu} {op : Operation} {ev : List Event}
    (i : Fin 2) (child : ShortResult c s t ⟨.output i, op⟩ ev)
    (result : Copied c t (copyDone t i) i) :
    ChildResult c s (copyDone t i) ⟨.output i, op⟩ (ev ++ copyEvents t i) := by
  have frame (p : Val) (away : ¬((Operand.output i).area (layout c.cpu)).Contains p) :
      (byteView (copyDone t i).mem).cells p = (byteView t.mem).cells p := by
    rw [result.words]
    exact copied_outside _ ((Operand.output i).address (layout c.cpu)) _ 12 ((Operand.output i).valid (valid_layout c)) p away
  have keeps (operand : Operand) (apart : operand ≠ .output i) :
      read (layout c.cpu) (copyDone t i).mem operand = read (layout c.cpu) t.mem operand := by
    apply read_agree (valid_layout c)
    intro p hit
    exact frame p (fun write => Operand.disjoint (valid_layout c) apart p ⟨hit,write⟩)
  refine ⟨child.path.append result.path, result.context, ⟨(copy_value result).trans child.value,
    (keeps (.temporary 0) (by intro eq; cases eq)).trans child.value, ?_⟩, ?_, ?_, ?_, ?_, result.live⟩
  · intro operand hOut hTemp
    exact (keeps operand hOut).trans (preserved_read (valid_layout c) hTemp.symm child.outside)
  · intro p nc no nd
    exact (frame p no).trans (child.outside p nc nd)
  · rw [result.pc, child.returns]; rfl
  · rw [result.kept .rsp (by decide), child.stack]
  · intro j
    exact (result.kept (savedReg j) (by fin_cases j <;> decide)).trans (child.kept j)

end Crypto.BlsG2Affine.X86_64
