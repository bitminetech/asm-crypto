import Proofs.BlsFpPow.RISCVStandardWrapper
import Proofs.BlsFpPow.RISCVNibble
import Proofs.HMACSHA256.RISCV64Frame

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.RISCV64 (Addr CPU Reg reg_put reg_advance reg_zero)
open Crypto.BlsFpPow.RISCV64 (Op execute)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlots frameSlot_index)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.Poly1305.RISCV64 (scalar)

def localBase (s : CPU) : Addr := s.reg 2#5 - 928#64
def savedBase (s : CPU) : Addr := s.reg 2#5 - 112#64

def save (lane : FrameSlot) : Op :=
  .core (scalar (.store .double lane.register 2#5 (BitVec.ofNat 64 (816 + 8 * lane.index))) 4)

def capture : List Op := .core (scalar (.addi 2 2 (-928#64)) 4) ::
  frameSlots.map save ++ [.core (scalar (.add 9 0 12) 2), .core (scalar (.add 18 0 11) 2)]

set_option maxRecDepth 16000 in
theorem capture_bytes : ((List.range 14).map (· * 4) ++ [56, 58]).map parse = capture.map some := by decide +kernel

private theorem spill_one (s : CPU) (lane : FrameSlot) : (save lane).step s =
    (s.advance 4).write (s.mem.write64 (s.reg 2#5 + BitVec.ofNat 64 (816 + 8 * lane.index)) (s.reg lane.register)) := rfl

private theorem spill_fields (s : CPU) (n : Nat) (fits : n ≤ 13) :
    let out := execute (((List.range n).map frameSlot).map save) s
    out.pc = s.pc + BitVec.ofNat 64 (4 * n) ∧ out.regs = s.regs ∧
      out.mem = writeWords s.mem (s.reg 2#5 + 816#64) (fun i => s.reg (frameSlot i).register) n := by
  induction n with
  | zero => exact ⟨by simp [execute], rfl, rfl⟩
  | succ n ih =>
    let mid := execute (((List.range n).map frameSlot).map save) s
    have ⟨pc, registers, memory⟩ := ih (by omega)
    change mid.pc = _ at pc
    change mid.regs = _ at registers
    change mid.mem = _ at memory
    simp only [List.range_succ, List.map_append, List.map_singleton, execute, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change ((save (frameSlot n)).step mid).pc = _ ∧ ((save (frameSlot n)).step mid).regs = _ ∧
      ((save (frameSlot n)).step mid).mem = _
    rw [spill_one]
    have lane := frameSlot_index ⟨n, by omega⟩
    have regs (r : Reg) : mid.reg r = s.reg r := by simp [CPU.reg, registers]
    refine ⟨?_, registers, ?_⟩
    · change mid.pc + 4#64 = _
      rw [pc, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · change mid.mem.write64 (mid.reg 2#5 + BitVec.ofNat 64 (816 + 8 * (frameSlot n).index)) (mid.reg (frameSlot n).register) = _
      simp only [memory, regs, lane, BitVec.ofNat_add, ← BitVec.add_assoc, writeWords]

theorem spilled_fields (s : CPU) :
    let out := execute (frameSlots.map save) s
    out.pc = s.pc + 52#64 ∧ out.regs = s.regs := by
  have lanes : frameSlots = (List.range 13).map frameSlot := by decide +kernel
  obtain ⟨pc, registers, _⟩ := spill_fields s 13 (by decide)
  rw [← lanes] at pc registers
  exact ⟨pc, registers⟩

structure Captured (s t : CPU) : Prop where
  pc : t.pc = s.pc + 60#64
  stack : t.reg 2#5 = localBase s
  destination : t.reg 9#5 = s.reg 12#5
  exponent : t.reg 18#5 = s.reg 11#5
  source : t.reg 10#5 = s.reg 10#5
  memory : t.mem = writeWords s.mem (savedBase s) (fun i => s.reg (frameSlot i).register) 13

private theorem move_effect (s : CPU) (dst src : Reg) :
    (Op.core (scalar (.add dst 0 src) 2)).step s = (s.advance 2).put dst (s.reg src) := by
  change (s.advance 2).put dst (s.reg 0 + s.reg src) = _
  rw [reg_zero]
  change (s.advance 2).put dst (0#64 + s.reg src) = _
  rw [BitVec.zero_add]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem capture_effect (s : CPU) : Captured s (execute capture s) := by
  let reserved := (s.advance 4).put 2#5 (localBase s)
  let spill := execute (frameSlots.map save) reserved
  have first : (Op.core (scalar (.addi 2 2 (-928#64)) 4)).step s = reserved := by
    unfold reserved localBase
    change (s.advance 4).put 2#5 (s.reg 2#5 + (-928#64)) = _
    rw [← BitVec.sub_eq_add_neg]
  have lanes : frameSlots = (List.range 13).map frameSlot := by decide +kernel
  have ⟨pc, regs, memory⟩ := spill_fields reserved 13 (by decide)
  rw [← lanes] at pc regs memory
  have code : execute capture s = (((spill.advance 2).put 9 (spill.reg 12)).advance 2).put 18 (spill.reg 11) := by
    simp only [capture, execute, List.foldl_cons, first, List.foldl_append, List.foldl_nil]
    change (Op.core (scalar (.add 18 0 11) 2)).step ((Op.core (scalar (.add 9 0 12) 2)).step spill) = _
    rw [move_effect, move_effect]
    have unchanged : ((spill.advance 2).put 9  (spill.reg 12)).reg 11 = spill.reg 11 := by
      simp [reg_put]
    rw [unchanged]
  rw [code]
  have reservedStack : reserved.reg 2#5 = localBase s := by
    change ((s.advance 4).put 2 (localBase s)).reg 2 = _
    simp [reg_put]
  have spillStack : spill.reg 2#5 = localBase s := by
    have same : spill.reg 2#5 = reserved.reg 2#5 := by simp [spill, CPU.reg, regs]
    exact same.trans reservedStack
  have held (r : Reg) (other : r ≠ 2#5) : spill.reg r = s.reg r := by
    have replicate : spill.reg r = reserved.reg r := by simp [spill, CPU.reg, regs]
    rw [replicate]
    by_cases zero : r = 0#5
    · subst r; rfl
    · simp [reserved, reg_put, zero, other]
  have old (j : Nat) (fits : j < 13) : reserved.reg (frameSlot j).register = s.reg (frameSlot j).register := by
    have checked : ∀ i : Fin 13, (frameSlot i.val).register ≠ 2#5 := by decide +kernel
    exact (by simpa [spill, CPU.reg, regs] using held (frameSlot j).register (checked ⟨j, fits⟩))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change spill.pc + 2#64 + 2#64 = _
    rw [pc]
    change s.pc + 4#64 + 52#64 + 2#64 + 2#64 = _
    simp only [BitVec.add_assoc]
    rfl
  · simpa [reg_put] using spillStack
  · simpa [reg_put] using held 12#5 (by decide)
  · simpa [reg_put] using held 11#5 (by decide)
  · simpa [reg_put] using held 10#5 (by decide)
  · change spill.mem = _
    rw [memory]
    have stack : reserved.reg 2#5 + 816#64 = savedBase s := by
      rw [reservedStack, localBase, savedBase]
      bv_omega
    rw [stack]
    have words : ∀ j, reserved.reg (frameSlot j).register = s.reg (frameSlot j).register := by
      intro j
      by_cases inside : j < 13
      · exact old j inside
      · have missing : frameSlots[j]? = none := List.getElem?_eq_none (by simp [frameSlots]; omega)
        change reserved.reg (frameSlots[j]?.getD ⟨j, 0⟩).register = s.reg (frameSlots[j]?.getD ⟨j, 0⟩).register
        rw [missing]
        rfl
    rw [funext words]
    rfl

end Crypto.BlsFpPow.RISCV64.Standard
