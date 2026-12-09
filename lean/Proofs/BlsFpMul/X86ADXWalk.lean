import Proofs.BlsFpMul.X86ADXMachine
import Proofs.BlsFpMul.X86ADXCorrection

namespace Crypto.BlsFpMul.X86_64.ADX

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (linear)
open Crypto.Poly1305.X86_64 (execute_live_before)

def codeSpan (ops : List Instr) : Nat := (ops.map Instr.len).sum

theorem walk_pc (s : Cpu) (ops : List Instr)
    (straight : ops.all (fun i => instructionAllowed i.op && linear i) = true)
    (live : (execute ops s).ms = none) : (execute ops s).rip = s.rip + BitVec.ofNat 64 (codeSpan ops) := by
  induction ops generalizing s with
  | nil => simp [codeSpan, execute]
  | cons i tail ih =>
    simp only [List.all_cons, Bool.and_eq_true] at straight
    have before := execute_live_before (i :: tail) s live
    have liveTail : (execute tail (X86.step i s)).ms = none := by simpa [execute] using live
    have afterward := execute_live_before tail (X86.step i s) liveTail
    have advance := (allowed_form straight.1.1).next_pc before afterward straight.1.2
    change (execute tail (X86.step i s)).rip = _
    rw [ih (X86.step i s) straight.2 liveTail, advance, BitVec.add_assoc, ← BitVec.ofNat_add]
    simp only [codeSpan, List.map_cons, List.sum_cons]

theorem product_pc (s : Cpu) (live : s.ms = none) :
    (execute productBody s).rip = s.rip + 130#64 := by
  have frame := product_body_frame s live
  rw [walk_pc _ _ (by decide +kernel) frame.2.1]
  rfl

set_option maxHeartbeats 10000000 in
theorem pool_pc (s : Cpu) (start width : Nat) (base : Crypto.Poly1305.Word) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 (start + 146 + width))
    (fits : start + 260 + width ≤ Standard.x86ADXModulusOffset + 40) :
    (execute (poolMulBody start width) s).rip = s.rip + 149#64 := by
  have frame := pool_body_frame s start width base live pc fits
  rw [walk_pc _ _ (by simp [poolMulBody, poolColumns, correctionBody, column, mulPool, finishCarries,
    carry, instructionAllowed, linear, Crypto.Kzg.FrMul.X86_64.instructionAllowed,
    Crypto.P256.ModAdd.X86_64.operationChecked, Crypto.ChaCha20.X86_64.relative] <;> decide +kernel) frame.2.1]
  rfl

end Crypto.BlsFpMul.X86_64.ADX
