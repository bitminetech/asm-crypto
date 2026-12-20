import Proofs.BlsFp2NegLegacy.Frame
import Proofs.BlsFp2NegLegacy.RISCVComposition
import Proofs.BlsFp2MulNr.RISCVEntry

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
namespace Crypto.BlsFp2NegLegacy.RISCV64

open Crypto.Baseline (Region)
open Crypto.BlsFp2Add.ARM64 (fieldRegion readCoefficients)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.RISCV64 (CPU Addr Reg reg_put reg_zero)
open Crypto.AES128CTR.RISCV64 (Op runDecoded run_append run_core)
open Crypto.Poly1305.RISCV64 (callerEnter caller_enter_execution reservedStack savedBase scalar)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.HMACSHA256.ARM64 (writeWords)

open Crypto.BlsFp2MulNr.RISCV64 (input output temporary frameMemory)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)

def entered (s : CPU) := runDecoded enter s
def stack (s : CPU) : Region := ⟨temporary s, 160⟩
def frame (s : CPU) : Region := slice (stack s) 48 112
def savePointers : List Op := [scalar (.add 9 0 10) 2, scalar (.add 18 0 11) 2].map .core

structure Entry (s t : CPU) : Prop where
  savedDst : t.reg 9#5 = output s
  savedSrc : t.reg 18#5 = input s
  stack : t.reg 2#5 = temporary s
  pc : t.pc = s.pc + 32#64
  memory : t.mem = frameMemory s

private theorem setup (s : CPU) :
    let out := runDecoded savePointers s
    out.reg 9#5 = output s ∧ out.reg 18#5 = input s ∧ out.reg 2#5 = s.reg 2#5 ∧
    out.pc = s.pc + 4#64 ∧ out.mem = s.mem := by
  simp (config := {decide := true}) [savePointers, runDecoded, input, output, scalar, Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    CPU.reg, CPU.put, CPU.advance, BitVec.add_assoc]

theorem entry (s : CPU) : Entry s (entered s) := by
  let f := Crypto.Poly1305.RISCV64.execute (callerEnter 48) s
  have stage : entered s = runDecoded savePointers f := by
    change runDecoded ((callerEnter 48).map Op.core ++ savePointers) s = _
    rw [run_append, run_core]
  obtain ⟨regs, pc, memory⟩ := caller_enter_execution s 48
  have kept (r : Reg) (other : r ≠ 2#5) : f.reg r = s.reg r := by
    have registers : f.regs = (s.put 2#5 (reservedStack s 48)).regs := regs
    calc
      _ = (s.put 2#5 (reservedStack s 48)).reg r := by simp only [CPU.reg, registers]
      _ = _ := by
        simp only [reg_put, if_neg other]
        split
        · rename_i zero
          rw [zero, reg_zero]
        · rfl
  have sp : f.reg 2#5 = temporary s := by
    change f.regs = _ at regs
    unfold CPU.reg
    rw [regs]
    change (s.put 2#5 (temporary s)).reg 2#5 = _
    rw [reg_put, if_neg (by decide), if_pos rfl]
  obtain ⟨savedD, savedS, stk, time, mem⟩ := setup f
  constructor <;> rw [stage]
  · exact savedD.trans (kept 10#5 (by decide))
  · exact savedS.trans (kept 11#5 (by decide))
  · exact stk.trans sp
  · rw [time, pc, BitVec.add_assoc]
    rfl
  · exact mem.trans memory

theorem frame_addr (s : CPU) : (frame s).base = savedBase s := by
  simp [frame, slice, stack, temporary, savedBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem entry_outside (s : CPU) (validStack : (stack s).Valid) (addr : Addr)
    (away : ¬(stack s).Contains addr) : (entered s).mem.cells addr = s.mem.cells addr := by
  rw [(entry s).memory]
  have valid : (frame s).Valid := slice_valid _ 48 112 validStack (by change 48+112 ≤ 160; decide) (by decide)
  have outside : ¬(frame s).Contains addr := fun hit =>
    away (slice_inside _ 48 112 validStack (by change 48+112 ≤ 160; decide) (by decide) _ hit)
  have gap := caller_outside_delta _ valid addr outside
  rw [frame_addr] at gap
  exact writeWords_outside _ _ _ 13 addr (Nat.le_trans (by decide : 104 ≤ 112) gap)

end Crypto.BlsFp2NegLegacy.RISCV64
