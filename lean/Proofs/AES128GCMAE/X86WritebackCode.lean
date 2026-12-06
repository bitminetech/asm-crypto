import Proofs.AES128GCMAE.X86HashSetup
import Proofs.Poly1305.X86AeadTagIO

namespace Crypto.AES128GCMAE.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect leaWord lea_word_effect
  saveWord save_word_effect storeImmediate store_immediate_effect move immediate_effect)

def combineTagWord (dst : GPR) (offset : Val) : Instr := ⟨.bin .xor .q (.reg dst) (.mem (fromReg .rsp offset)), 8⟩
def tagAddressOp : Instr := ⟨.lea .q .rcx {base := some .r14, index := some .r15, disp := 24#64}, 5⟩
def successStatus : Instr := ⟨.mov .d (.reg .rax) (.imm 0#64), 5⟩

def writebackCode : List Instr :=
  [loadWord .rax .rsp 768#64 8, combineTagWord .rax 720#64,
    loadWord .rdx .rsp 776#64 8, combineTagWord .rdx 728#64, tagAddressOp,
    saveWord .rcx 0#64 .rax 3, saveWord .rcx 8#64 .rdx 4,
    storeImmediate .r14 8#64 24#64 8, leaWord .rax .r15 16#64 4,
    saveWord .r14 16#64 .rax 4, successStatus]

set_option maxRecDepth 10000 in
theorem writeback_code_bound : outputWrites = writebackCode := by decide +kernel

theorem combine_tag_word (s : Cpu) (dst : GPR) (off : Val) (live : s.ms = none) :
    step (combineTagWord dst off) s =
      let value := s.regs.get dst ^^^ s.mem.readSize .q (s.regs.get .rsp + off)
      {s with
        regs := s.regs.set dst value
        flags := Flags.logic .q value (s.oracle.bits s.oracle.cursor) s.flags
        oracle := {s.oracle with cursor := s.oracle.cursor + 1}
        rip := s.rip + 8#64} := by
  rw [combineTagWord, step_xor_reg_op _ _ _ _ live rfl]
  simp [Cpu.getReg, Cpu.readOperand, Cpu.readMem, fromReg, Ea.addr, Ea.offset, Value.trunc_q, Value.writeView_q, BitVec.add_comm]

def tagAddress (s : Cpu) : Val := s.regs.get .r14 + s.regs.get .r15 + 24#64

theorem tag_address_effect (s : Cpu) (live : s.ms = none) :
    step tagAddressOp s = {s with regs := s.regs.set .rcx (tagAddress s), rip := s.rip + 5#64} := by
  simp [tagAddressOp, tagAddress, step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, Cpu.setReg,
    Ea.addr, Ea.offset, Scale.toVal, Value.trunc_q, Value.writeView_q, BitVec.add_comm]

theorem success_status_effect (s : Cpu) (live : s.ms = none) :
    step successStatus s = {s with regs := s.regs.set .rax 0#64, rip := s.rip + 5#64} := by
  simp (config := {decide := true}) [successStatus, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Value.writeView, Value.trunc, Size.mask]

def tagLow (s : Cpu) : Val := s.mem.readSize .q (s.regs.get .rsp + 768#64) ^^^ s.mem.readSize .q (s.regs.get .rsp + 720#64)
def tagHigh (s : Cpu) : Val := s.mem.readSize .q (s.regs.get .rsp + 776#64) ^^^ s.mem.readSize .q (s.regs.get .rsp + 728#64)
def writeTag (s : Cpu) : Mem :=
  (s.mem.writeSize .q (tagAddress s) (tagLow s)).writeSize .q (tagAddress s + 8#64) (tagHigh s)

def writeOutput (s : Cpu) : Mem :=
  ((writeTag s).writeSize .q (s.regs.get .r14 + 8#64) 24#64).writeSize .q
    (s.regs.get .r14 + 16#64) (s.regs.get .r15 + 16#64)

structure OutputStoreResult (s out : Cpu) : Prop where
  memory : out.mem = writeOutput s
  status : out.regs.get .rax = 0#64
  stack : out.regs.get .rsp = s.regs.get .rsp
  pc : out.rip = s.rip + 65#64
  live : out.ms = none

attribute [local irreducible] Mem.readSize Mem.writeSize

set_option maxRecDepth 10500 in
set_option maxHeartbeats 4800000 in
theorem output_store_effect (s : Cpu) (live : s.ms = none) : OutputStoreResult s (execute outputWrites s) := by
  rw [writeback_code_bound]
  simp only [writebackCode, execute, List.foldl_cons, List.foldl_nil]
  simp (config := {decide := true}) only [load_word_effect, combine_tag_word, tag_address_effect, save_word_effect,
    store_immediate_effect, lea_word_effect, success_status_effect, live, Regs.get_set_same, Regs.get_set_ne,
    BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero, tagAddress, BitVec.ofNat_eq_ofNat]
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  simp only [writeOutput, writeTag, tagLow, tagHigh, tagAddress, BitVec.add_assoc, BitVec.reduceAdd]

end Crypto.AES128GCMAE.X86_64
