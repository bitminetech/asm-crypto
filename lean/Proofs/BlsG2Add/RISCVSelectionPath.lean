import Proofs.BlsG2Add.RISCVSelectLoop
import Proofs.BlsG2Add.RISCVLoopPath

set_option autoImplicit false
set_option maxRecDepth 16500
set_option maxHeartbeats 4500000

namespace Crypto.BlsG2Add.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.BlsG2Double.RISCV64 (loop loopEvents)
open Crypto.BlsG2Double (pointRegion pointValue)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)

theorem select_path {initial s : CPU} {off : Nat} (placed : Placed initial s)
    (pc : s.pc = initial.pc+BitVec.ofNat 64 off)
    (cert : checkFragment riscvInstructions off (aesOps selectCycle) = true)
    (start : SelectReady s)
    (read : ∀ r ∈ readRegisters, ∀ i : Fin 36,
      (Access.read (s.reg r+BitVec.ofNat 64 (8 * i.val)) .double).permitted s.mem = true)
    (write : ∀ i : Fin 36, (Access.write (s.reg 19#5+BitVec.ofNat 64 (8 * i.val)) .double).permitted s.mem = true)
    (n : Nat) (fits : n ≤ 36) :
    Path initial s (loopEvents selectCycle s n) (loop selectCycle n s) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    have old := ih (by omega)
    have done := select_loop s start n (by omega)
    have here : (loop selectCycle n s).pc = initial.pc+BitVec.ofNat 64 off := by
      rw [done.pc,if_neg (by omega : n ≠ 36),pc]
    have inputs (r : Reg) (found : r ∈ [24#5,29#5,28#5,9#5,18#5]) :
        (Access.read ((loop selectCycle n s).reg r) .double).permitted (loop selectCycle n s).mem = true := by
      have allowed : r ∈ readRegisters := found
      have cursor : r ∈ cursorRegisters := by
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at found
        rcases found with rfl | rfl | rfl | rfl | rfl <;> decide
      rw [done.cursors r cursor]
      exact old.keeps_grant _ (read r allowed ⟨n,by omega⟩)
    have output : (Access.write ((loop selectCycle n s).reg 19#5) .double).permitted (loop selectCycle n s).mem = true := by
      rw [done.cursors 19#5 (by decide)]
      exact old.keeps_grant _ (write ⟨n,by omega⟩)
    exact old.append (fragment_path (old.keeps_placed placed) here cert (select_grants _ inputs output))

theorem selected_exterior (s : CPU) (ready : SelectReady s) (p : Addr)
    (outside : ¬(pointRegion (s.reg 19#5)).Contains p) :
    (loop selectCycle 36 s).mem.cells p = s.mem.cells p := by
  rw [(select_loop s ready 36 (by decide)).memory]
  exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ ready.extent p outside)

end Crypto.BlsG2Add.RISCV64
