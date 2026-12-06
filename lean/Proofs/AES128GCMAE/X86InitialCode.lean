import Proofs.AES128GCMAE.X86Fragments
import Proofs.Poly1305.X86AeadEffects

namespace Crypto.AES128GCMAE.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (storeImmediate store_immediate_effect move move_effect leaWord lea_word_effect)

def clearBlockWords : List Instr := (List.range 8).map fun index =>
  storeImmediate .rsp (BitVec.ofNat 64 (704 + 8 * index)) 0#64 12

def loadNonceWord (width : Size) (dst : GPR) (off : Val) (len : Nat) : Instr :=
  ⟨.mov width (.reg dst) (.mem (fromReg .rbp off)), len⟩

def storeLocal (width : Size) (src : GPR) (off : Val) (len : Nat) : Instr :=
  ⟨.mov width (.mem (fromReg .rsp off)) (.reg src), len⟩

def storeLocalImmediate (width : Size) (off value : Val) (len : Nat) : Instr :=
  ⟨.mov width (.mem (fromReg .rsp off)) (.imm value), len⟩

def nonceCode : List Instr :=
  [loadNonceWord .q .rax 0#64 4, loadNonceWord .d .rdx 8#64 3,
    storeLocal .q .rax 720#64 8, storeLocal .d .rdx 728#64 7, storeLocalImmediate .d 732#64 0x01000000#64 11,
    storeLocal .q .rax 800#64 8, storeLocal .d .rdx 808#64 7, storeLocalImmediate .d 812#64 0x02000000#64 11]

def firstEncryptionArgs : List Instr :=
  [storeImmediate .rsp 768#64 0#64 12, storeImmediate .rsp 776#64 0#64 12,
    move .rdi .rsp, leaWord .rsi .rsp 704#64 8]

set_option maxRecDepth 12000 in
theorem initial_blocks_code : initialBlocks = (clearBlockWords ++ nonceCode) ++ firstEncryptionArgs := by
  decide +kernel

def clearedBlocks (s : Cpu) : Mem :=
  (List.range 8).foldl (fun m i => m.writeSize .q (s.regs.get .rsp + BitVec.ofNat 64 (704 + 8 * i)) 0#64) s.mem

private theorem clear_blocks_general (s : Cpu) (indices : List Nat) (live : s.ms = none) :
    execute (indices.map fun index => storeImmediate .rsp (BitVec.ofNat 64 (704 + 8 * index)) 0#64 12) s =
      {s with
        mem := indices.foldl (fun m i => m.writeSize .q (s.regs.get .rsp + BitVec.ofNat 64 (704 + 8 * i)) 0#64) s.mem,
        rip := s.rip + BitVec.ofNat 64 (12 * indices.length)} := by
  induction indices generalizing s with
  | nil => simp [execute]
  | cons i tail ih =>
    let op := storeImmediate .rsp (BitVec.ofNat 64 (704 + 8 * i)) 0#64 12
    have h := store_immediate_effect s .rsp (BitVec.ofNat 64 (704 + 8 * i)) 0#64 12 live
    change execute _ (step op s) = _
    rw [show step op s = _ from h]
    rw [ih _ (by exact live)]
    simp only [List.foldl_cons, List.length_cons, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    rw [BitVec.add_comm (BitVec.ofNat 64 (12 * tail.length)) 12#64]

theorem cleared_blocks_effect (s : Cpu) (live : s.ms = none) :
    execute clearBlockWords s = {s with mem := clearedBlocks s, rip := s.rip + 96#64} :=
  clear_blocks_general s (List.range 8) live

theorem load_nonce (s : Cpu) (width : Size) (dst : GPR) (off : Val) (len : Nat) (live : s.ms = none) :
    step (loadNonceWord width dst off len) s =
      {s with
        regs := s.regs.set dst (Value.writeView width (s.regs.get dst) (s.mem.readSize width (s.regs.get .rbp + off))),
        rip := s.rip + BitVec.ofNat 64 len} := by
  simp [loadNonceWord, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm, Cpu.writeOperand, Cpu.getReg, Cpu.readOperand,
    Cpu.readMem, Cpu.setReg, Cpu.setRip, fromReg, Ea.addr, Ea.offset, BitVec.add_comm]

theorem store_local (s : Cpu) (width : Size) (src : GPR) (off : Val) (len : Nat) (live : s.ms = none) :
    step (storeLocal width src off len) s =
      {s with
        mem := s.mem.writeSize width (s.regs.get .rsp + off) (Value.trunc width (s.regs.get src)),
        rip := s.rip + BitVec.ofNat 64 len} := by
  simp [storeLocal, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm, Cpu.writeOperand, Cpu.getReg, Cpu.readOperand,
    Cpu.writeMem, Cpu.setRip, fromReg, Ea.addr, Ea.offset, BitVec.add_comm]

theorem store_local_imm (s : Cpu) (width : Size) (off value : Val) (len : Nat) (live : s.ms = none) :
    step (storeLocalImmediate width off value len) s =
      {s with
        mem := s.mem.writeSize width (s.regs.get .rsp + off) (Value.trunc width value),
        rip := s.rip + BitVec.ofNat 64 len} := by
  simp [storeLocalImmediate, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm,
    Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, fromReg, Ea.addr, Ea.offset, BitVec.add_comm]

def nonceFirst (s : Cpu) : Val := s.mem.readSize .q (s.regs.get .rbp)
def nonceLast (s : Cpu) : Val := s.mem.readSize .d (s.regs.get .rbp + 8#64)

def nonceMemory (s : Cpu) : Mem :=
  let sp := s.regs.get .rsp
  let h := nonceFirst s
  let l := Value.trunc .d (nonceLast s)
  let m := ((s.mem.writeSize .q (sp + 720#64) h).writeSize .d (sp + 728#64) l).writeSize .d (sp + 732#64) 0x01000000#64
  ((m.writeSize .q (sp + 800#64) h).writeSize .d (sp + 808#64) l).writeSize .d (sp + 812#64) 0x02000000#64

set_option maxRecDepth 11500 in
set_option maxHeartbeats 3800000 in
theorem nonce_effect (s : Cpu) (live : s.ms = none) :
    execute nonceCode s = {s with
      mem := nonceMemory s,
      regs := (s.regs.set .rax (nonceFirst s)).set .rdx (Value.trunc .d (nonceLast s)), rip := s.rip + 59#64} := by
  simp only [nonceCode, execute, List.foldl_cons, List.foldl_nil]
  simp (config := {decide := true}) only [load_nonce, store_local, store_local_imm, live, nonceFirst, nonceLast, nonceMemory,
    Regs.get_set_ne, Regs.get_set_same, Value.trunc_q, Value.writeView_q, Value.writeView, BitVec.add_zero,
    BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat]
  simp (config := {decide := true}) [Value.trunc, Size.mask, BitVec.and_assoc, BitVec.and_self]

set_option maxRecDepth 9000 in
theorem first_encryption_args (s : Cpu) (live : s.ms = none) :
    execute firstEncryptionArgs s = {s with
      mem := (s.mem.writeSize .q (s.regs.get .rsp + 768#64) 0#64).writeSize .q (s.regs.get .rsp + 776#64) 0#64,
      regs := (s.regs.set .rdi (s.regs.get .rsp)).set .rsi (s.regs.get .rsp + 704#64), rip := s.rip + 35#64} := by
  simp only [firstEncryptionArgs, execute, List.foldl_cons, List.foldl_nil]
  simp (config := {decide := true}) only [store_immediate_effect, move_effect, lea_word_effect, live,
    Regs.get_set_ne, BitVec.add_assoc, BitVec.reduceAdd]

end Crypto.AES128GCMAE.X86_64
