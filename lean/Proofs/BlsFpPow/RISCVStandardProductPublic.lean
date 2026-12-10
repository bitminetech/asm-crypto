import Proofs.BlsFpPow.RISCVStandardProductResult
import Proofs.BlsFpPow.RISCVStandardProductInputs

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.RISCV64 (Addr CPU Access Reg)
open Crypto.Poly1305.RISCV64 (PublicFlow Replay observations)
open Crypto.BlsFpMul.RISCV64.StandardCall (initialRegisters public_trace)

theorem entry_link (base : Addr) (site : Site) (s : CPU) :
    (entryState base site s).reg 1#5 = returnAddress base site := by
  have fields (cpu : CPU) (target link : Addr) :
      ({ cpu.put 1#5 link with pc := target } : CPU).reg 1#5 = link := by
    change (cpu.put 1#5 link).reg 1#5 = link
    simp
  exact fields s (calleeBase base) (returnAddress base site)

set_option maxRecDepth 16000 in
theorem product_public {base : Addr} {a b : Invocation base} {s t : CPU} (site : Site) {d x y : Slot}
    (stack : a.cpu.reg 2#5 = b.cpu.reg 2#5)
    (left : ProductOperands a site s d x y) (right : ProductOperands b site t d x y) :
    Crypto.Poly1305.RISCV64.observations Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode (entryState base site s) =
      Crypto.Poly1305.RISCV64.observations Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode (entryState base site t) := by
  have localSame : localBase a.cpu = localBase b.cpu := congrArg (· - 928#64) stack
  have slots (i : Slot) : (slot a.cpu i).base = (slot b.cpu i).base := by
    rw [slot_address, slot_address, localSame]
  apply public_trace
  refine ⟨rfl, ?_⟩
  intro r member
  simp only [initialRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · change (entryState base site s).reg 1#5 = (entryState base site t).reg 1#5
    exact (entry_link base site s).trans (entry_link base site t).symm
  · change (entryState base site s).reg 2#5 = (entryState base site t).reg 2#5
    rw [callee_reg _ _ _ _ (by decide), callee_reg _ _ _ _ (by decide),
      left.working.stack, right.working.stack, localSame]
  · change (entryState base site s).reg 10#5 = (entryState base site t).reg 10#5
    rw [callee_reg _ _ _ _ (by decide), callee_reg _ _ _ _ (by decide), left.left, right.left, slots]
  · change (entryState base site s).reg 11#5 = (entryState base site t).reg 11#5
    rw [callee_reg _ _ _ _ (by decide), callee_reg _ _ _ _ (by decide), left.right, right.right, slots]
  · change (entryState base site s).reg 12#5 = (entryState base site t).reg 12#5
    rw [callee_reg _ _ _ _ (by decide), callee_reg _ _ _ _ (by decide), left.dest, right.dest, slots]

end Crypto.BlsFpPow.RISCV64.Standard
