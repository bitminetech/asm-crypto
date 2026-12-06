import Proofs.SHA512Block.RISCV64FrameImages

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.Poly1305.RISCV64
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlots)
open Crypto.SHA512SeedImage.RISCV64 (final)

def seedFinalizeFrameImage := final.take 14
def seedFinalizeStatusImage := (final.drop 90).take 1
def seedFinalizeReturnImage := final.drop 91
def seedFinalizeStatus : List Op := [scalar (.addi 10 0 0) 2]

def seedFinalizeEntered (s : CPU) := execute (callerEnter 0) s

theorem seedFinalizeEntered_stack (s : CPU) :
    (seedFinalizeEntered s).reg 2#5 = savedBase s := by
  have regs := (caller_enter_execution s 0).1
  unfold CPU.reg
  rw [show (seedFinalizeEntered s).regs = _ from regs]
  change (s.put 2#5 (savedBase s)).reg 2#5 = _
  simp

theorem seedFinalizeEntered_register (s : CPU) (r : Reg) (hne : r ≠ 2#5) :
    (seedFinalizeEntered s).reg r = s.reg r := by
  have regs := (caller_enter_execution s 0).1
  have same : (seedFinalizeEntered s).reg r = (s.put 2#5 (savedBase s)).reg r := by
    unfold CPU.reg
    rw [show (seedFinalizeEntered s).regs = _ from regs]
    rfl
  rw [same, Crypto.RISCV64.reg_put, if_neg hne]
  split
  · rename_i zero
    rw [zero, Crypto.RISCV64.reg_zero]
  · rfl

theorem seedFinalizeStatus_effect (s : CPU) :
    let out := execute seedFinalizeStatus s
    out.reg 10#5 = 0#64 ∧ out.reg 2#5 = s.reg 2#5 ∧ out.mem = s.mem ∧ out.pc = s.pc + 2#64 := by
  refine ⟨?_, ?_, rfl, rfl⟩ <;> simp (config := {decide := true}) [seedFinalizeStatus, execute,
    scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step]
  exact Crypto.RISCV64.reg_zero s

private theorem reload_keeps_status (n : Nat) (s : CPU) (slots : List Crypto.HMACSHA256.RISCV64.FrameSlot)
    (untouched : ∀ slot ∈ slots, slot.register ≠ 10#5) :
    (slots.foldl (reloadSlot n) s).reg 10#5 = s.reg 10#5 := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot tail ih =>
    rw [List.foldl_cons, ih _ (fun q h => untouched q (List.mem_cons_of_mem _ h)), reloadSlot,
      Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance,
      if_neg (by decide : (10#5 : Reg) ≠ 0),
      if_neg (Ne.symm (untouched slot List.mem_cons_self))]

attribute [local irreducible] reloadedFrame

theorem callerLeave_keeps_status (s : CPU) (n : Nat) :
    (execute (callerLeave n) s).reg 10#5 = s.reg 10#5 := by
  rw [caller_leave_execution]
  change (((reloadedFrame n s).advance 2).put 2#5 _).reg 10#5 = _
  rw [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, if_neg (by decide : (10#5 : Reg) ≠ 0),
    if_neg (by decide : (10#5 : Reg) ≠ 2#5)]
  unfold reloadedFrame
  exact reload_keeps_status n s frameSlots (by decide +kernel)

end Crypto.SHA512Block.RISCV64
