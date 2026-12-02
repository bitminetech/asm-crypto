import Proofs.AES128CTR.RISCV64CounterIO
import Proofs.AES128CTR.RISCV64RegisterFrame
import Proofs.Poly1305.RISCV64CallerFrame

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.Poly1305.RISCV64 (callerEnter callerLeave caller_enter_execution reservedStack savedBase)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords writeWords_outside)

private def scalar (op : Crypto.RISCV64.Op) (width : Nat) : Op :=
  .core (Crypto.Poly1305.RISCV64.scalar op width)

def ctrXorPC (base : BitVec 64) (offset : Nat) : BitVec 64 :=
  base + BitVec.ofNat 64 (ctrXorOffset + offset)

def ctrXorStack (s : CPU) : BitVec 64 := reservedStack s 64

def ctrXorArguments : List Op :=
  [scalar (.add 9 0 10) 2, scalar (.add 18 0 12) 2, scalar (.add 19 0 13) 2,
    scalar (.add 20 0 14) 2, scalar (.add 21 0 15) 2]

def ctrXorEnter (s : CPU) : CPU := Crypto.Poly1305.RISCV64.execute (callerEnter 64) s
def ctrXorPrepared (s : CPU) : CPU := runDecoded ctrXorArguments (ctrXorEnter s)
def ctrXorStart (s : CPU) : CPU := runLoadCounter (ctrXorPrepared s)

theorem ctr_xor_frame_code_bound :
    (ctrXorInstructions.take 14).mapM decodeChunk = some ((callerEnter 64).map Op.core) ∧
    ((ctrXorInstructions.drop 14).take 5).mapM decodeChunk = some ctrXorArguments ∧
    (ctrXorInstructions.drop 142).mapM decodeChunk = some ((callerLeave 64).map Op.core) := by
  decide +kernel

theorem ctr_pc_plus (base : BitVec 64) (offset bytes : Nat) :
    ctrXorPC base offset + BitVec.ofNat 64 bytes = ctrXorPC base (offset + bytes) := by
  rw [ctrXorPC, ctrXorPC, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]

private theorem ctr_arguments_effect (s : CPU) :
    runDecoded ctrXorArguments s = (((((s.advance 10).put 9#5 (s.reg 10#5)).put 18#5 (s.reg 12#5)).put
      19#5 (s.reg 13#5)).put 20#5 (s.reg 14#5)).put 21#5 (s.reg 15#5) := by
  simp (config := {decide := true}) [ctrXorArguments, runDecoded, scalar, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put]
  simp [Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.put, BitVec.add_assoc, show s.reg 0#5 = 0#64 from rfl]

theorem load_counter_preserved (s : CPU) (r : Reg) (high : r ≠ 22#5) (low : r ≠ 23#5) (scratch : r ≠ 31#5) :
    (runLoadCounter s).reg r = s.reg r := by
  unfold runLoadCounter
  rw [run_append]
  exact ((load_counter_word_effect (runDecoded (loadCounterWordCode false) s) true).2.2.1 r low scratch).trans
    ((load_counter_word_effect s false).2.2.1 r high scratch)

def ctrSavedMemory (s : CPU) : Crypto.RISCV64.Memory :=
  writeWords s.mem (savedBase s) (fun i => s.reg (frameSlot i).register) 13

def CtrCounterRead (s : CPU) : Prop :=
  ∀ i : Fin 16, 104 ≤ (s.reg 11#5 + BitVec.ofNat 64 i.val - savedBase s).toNat

structure CtrXorEntryResult (base : BitVec 64) (s out : CPU) : Prop where
  schedule : out.reg 9#5 = s.reg 10#5
  source : out.reg 18#5 = s.reg 12#5
  target : out.reg 19#5 = s.reg 13#5
  count : out.reg 20#5 = s.reg 14#5
  mode : out.reg 21#5 = s.reg 15#5
  counter : counterRegisters out = readCounter s.mem (s.reg 11#5)
  stack : out.reg 2#5 = ctrXorStack s
  memory : out.mem = ctrSavedMemory s
  pc : out.pc = ctrXorPC base 0xba

attribute [local irreducible] runDecoded runLoadCounter

set_option maxRecDepth 8192 in
theorem ctr_xor_entry_effect (base : BitVec 64) (s : CPU) (pc : s.pc = ctrXorPC base 0) (access : CtrCounterRead s) :
    CtrXorEntryResult base s (ctrXorStart s) := by
  let opened := ctrXorEnter s
  let args := ctrXorPrepared s
  let out := ctrXorStart s
  obtain ⟨regs, position, saved⟩ := caller_enter_execution s 64
  have initial (r : Reg) : opened.reg r = (s.put 2#5 (ctrXorStack s)).reg r := by
    unfold Crypto.RISCV64.CPU.reg
    rw [show opened.regs = _ from regs]
    rfl
  have prepare : args = _ := ctr_arguments_effect opened
  have mem : args.mem = ctrSavedMemory s := by
    rw [prepare]
    exact saved
  have counterPtr : args.reg 11#5 = s.reg 11#5 := by
    rw [prepare]
    simp (config := {decide := true}) [Crypto.RISCV64.reg_put, initial]
  have initialPC : args.pc = ctrXorPC base 0x26 := by
    rw [prepare]
    simp only [Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, show opened.pc = _ from position, pc,
      ctr_pc_plus]
  obtain ⟨counter, kept, cursor⟩ := load_counter_effect args
  have finalReg (r : Reg) (a : r ≠ 22#5) (b : r ≠ 23#5) (c : r ≠ 31#5) : out.reg r = args.reg r :=
    load_counter_preserved args r a b c
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, kept.trans mem, ?_⟩
  · rw [finalReg 9#5 (by decide) (by decide) (by decide), prepare]
    simp (config := {decide := true}) [Crypto.RISCV64.reg_put, initial]
  · rw [finalReg 18#5 (by decide) (by decide) (by decide), prepare]
    simp (config := {decide := true}) [Crypto.RISCV64.reg_put, initial]
  · rw [finalReg 19#5 (by decide) (by decide) (by decide), prepare]
    simp (config := {decide := true}) [Crypto.RISCV64.reg_put, initial]
  · rw [finalReg 20#5 (by decide) (by decide) (by decide), prepare]
    simp (config := {decide := true}) [Crypto.RISCV64.reg_put, initial]
  · rw [finalReg 21#5 (by decide) (by decide) (by decide), prepare]
    simp (config := {decide := true}) [Crypto.RISCV64.reg_put, initial]
  · have low (half : Fin 2) : args.mem.read64 (s.reg 11#5 + BitVec.ofNat 64 (8 * half.val)) =
        s.mem.read64 (s.reg 11#5 + BitVec.ofNat 64 (8 * half.val)) := by
      apply read64_eq_of_cells
      intro j
      rw [mem, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact writeWords_outside _ _ _ _ _ (access ⟨8 * half.val + j.val, by have := half.isLt; have := j.isLt; omega⟩)
    have first : args.mem.read64 (s.reg 11#5) = s.mem.read64 (s.reg 11#5) := by
      simpa only [show BitVec.ofNat 64 (8 * (0 : Fin 2).val) = 0#64 from rfl, BitVec.add_zero] using low 0
    rw [show counterRegisters out = _ from counter, counterPtr, readCounter, readCounter, first,
      show args.mem.read64 (s.reg 11#5 + 8#64) = s.mem.read64 (s.reg 11#5 + 8#64) from low 1]
  · rw [finalReg 2#5 (by decide) (by decide) (by decide), prepare]
    simp (config := {decide := true}) [Crypto.RISCV64.reg_put, initial]
  · rw [show out.pc = _ from cursor, initialPC]
    exact ctr_pc_plus base 0x26 148

end Crypto.AES128CTR.RISCV64
