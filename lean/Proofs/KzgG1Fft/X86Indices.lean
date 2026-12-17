import Proofs.KzgG1Fft.X86Operations
import Proofs.KzgG1Fft.Index
import Proofs.KzgBitReversal.X86Address
import Proofs.Poly1305.X86MacFragments
import Proofs.KzgBatchInverse.X86Step

namespace Crypto.Kzg.G1Fft.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (step_add_operand execute_append)
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

open Crypto.KzgBitReversal.X86_64 (signed_low_product)
def locate := indicesOps.take 5
def storePair := indicesOps.drop 5

def Located (s t : Cpu) (lo hi offset : Val) : Prop :=
  t.rip = s.rip + 19#64 ∧ t.mem = s.mem ∧ t.ms = none ∧
  t.regs.get .r9 = lo ∧ t.regs.get .r11 = hi ∧ t.regs.get .r10 = offset ∧
  t.regs.get .rsp = s.regs.get .rsp ∧ t.regs.get .rbx = s.regs.get .rbx ∧
  t.regs.get .rbp = s.regs.get .rbp ∧ t.regs.get .r12 = s.regs.get .r12 ∧
  t.regs.get .r13 = s.regs.get .r13 ∧ t.regs.get .r14 = s.regs.get .r14 ∧ t.regs.get .r15 = s.regs.get .r15

theorem locate_effect (s : Cpu) (live : s.ms = none) :
    let h := s.regs.get .r14
    let offset := s.regs.get .r13 &&& (h - 1#64)
    let l := s.regs.get .r13 + s.regs.get .r13 - offset
    Located s (execute locate s) l (l+h) offset := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [locate,indicesOps,List.take_succ_cons,List.take_zero,execute,List.foldl_cons,List.foldl_nil]
  rw [step_lea .q .r10 _ live rfl,step_and_reg_reg _ _ _ (by exact live),
    step_lea .q .r9 _ (by exact live) rfl,step_sub_reg_reg _ _ _ (by exact live),
    step_lea _ _ _ (by exact live) rfl]
  simp (config := {decide := true}) [Located,Flags.subResult,Cpu.getReg,Cpu.setFlags,Cpu.setReg,Cpu.setRip,
    Value.writeView,Value.trunc,Size.mask,full,live,BitVec.add_assoc,Ea.offset,Scale.toVal,
    Regs.get_set_same,Regs.get_set_ne,fromReg,Ea.addr,BitVec.and_comm,BitVec.sub_eq_add_neg]

def record (s : Cpu) (lo hi : Val) : Mem :=
  let sp := s.regs.get .rsp
  let start := s.regs.get .rbx
  (s.mem.writeSize .q sp ((lo * 144#64) + start)).writeSize .q (sp + 8#64) ((hi * 144#64) + start)

def IndexResult (s t : Cpu) (lo hi root : Val) (width : Nat) : Prop :=
  t.rip = s.rip + BitVec.ofNat 64 width ∧ t.mem = record s lo hi ∧ t.ms = none ∧
  t.regs.get .rdi = (root <<< 5) + s.regs.get .r12 ∧ t.regs.get .rsi = s.regs.get .rsp + 304#64 ∧ t.regs.get .rsp = s.regs.get .rsp ∧ t.regs.get .rbx = s.regs.get .rbx ∧
  t.regs.get .rbp = s.regs.get .rbp ∧ t.regs.get .r12 = s.regs.get .r12 ∧
  t.regs.get .r13 = s.regs.get .r13 ∧ t.regs.get .r14 = s.regs.get .r14 ∧ t.regs.get .r15 = s.regs.get .r15

theorem product_r9 (s : Cpu) (live : s.ms = none) :
    let out := step ⟨.imulr .q .r9 (.reg .rcx) none,4⟩ s
    out = {s with regs := s.regs.set .r9 (s.regs.get .r9 * s.regs.get .rcx), rip := s.rip + 4#64, flags := out.flags, oracle := out.oracle} := by
  simp (config := {decide := true}) [step,Cpu.stopped,live,Op.lockIllegal,Cpu.readOperand,Cpu.getReg,
    signed_low_product,imulrEncodable,Cpu.undefBit,Cpu.setFlags,Cpu.setReg,Cpu.setRip]

theorem product_r11 (s : Cpu) (live : s.ms = none) :
    let out := step ⟨.imulr .q .r11 (.reg .rcx) none,4⟩ s
    out = {s with regs := s.regs.set .r11 (s.regs.get .r11 * s.regs.get .rcx), rip := s.rip + 4#64, flags := out.flags, oracle := out.oracle} := by
  simp (config := {decide := true}) [step,Cpu.stopped,live,Op.lockIllegal,Cpu.readOperand,Cpu.getReg,
    signed_low_product,imulrEncodable,Cpu.undefBit,Cpu.setFlags,Cpu.setReg,Cpu.setRip]

theorem product_rdi (s : Cpu) (live : s.ms = none) :
    let out := step ⟨.imulr .q .rdi (.reg .r10) none,4⟩ s
    out = {s with regs := s.regs.set .rdi (s.regs.get .rdi * s.regs.get .r10), rip := s.rip + 4#64, flags := out.flags, oracle := out.oracle} := by
  simp (config := {decide := true}) [step,Cpu.stopped,live,Op.lockIllegal,Cpu.readOperand,Cpu.getReg,
    signed_low_product,imulrEncodable,Cpu.undefBit,Cpu.setFlags,Cpu.setReg,Cpu.setRip]

theorem store_effect (s : Cpu) (live : s.ms = none) :
    IndexResult s (execute storePair s) (s.regs.get .r9) (s.regs.get .r11)
      (s.regs.get .r15 * s.regs.get .r10) 50 := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [storePair,indicesOps,List.drop_succ_cons,List.drop_zero,execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_imm .d .rcx _ live,product_r9 _ (by exact live),
    step_add_reg_reg .q .r9 _ (by exact live),step_mov_mem_reg .q _ .r9 (by exact live) rfl,
    product_r11 _ (by exact live),step_add_reg_reg .q .r11 _ (by exact live),
    step_mov_mem_reg .q _ .r11 (by exact live) rfl,step_mov_reg_reg .q .rdi _ (by exact live),
    product_rdi _ (by exact live),step_shift_reg_nonzero .shl .q .rdi _ (by exact live) (by decide),
    step_add_reg_reg .q .rdi _ (by exact live),step_lea _ _ _ (by exact live) rfl]
  simp (config := {decide := true}) [IndexResult,record,Cpu.getReg,Cpu.setFlags,Cpu.setReg,
    Cpu.setRip,Cpu.undefBit,Flags.shiftCount,Flags.addResult,Value.writeView,Value.trunc,Size.mask,
    full,live,BitVec.add_assoc,Ea.offset,Scale.toVal,Regs.get_set_same,Regs.get_set_ne,fromReg,Ea.addr]

theorem indices_correct (s : Cpu) (live : s.ms = none) (c : Cursor) {k : Nat} (hc : c.Valid k) (hk : k < 59)
    (depth : s.regs.get .r14 = Cursor.word c.half) (pos : s.regs.get .r13 = Cursor.word c.j)
    (factor : s.regs.get .r15 = Cursor.word c.m) :
    IndexResult s (execute indices s) (Cursor.word c.lo)
      (Cursor.word c.hi) (Cursor.word c.root) 69 := by
  rw [indices_bytes,show indicesOps = locate ++ storePair from (List.take_append_drop 5 indicesOps).symm,
    execute_append]
  have h := locate_effect s live
  dsimp only at h
  rw [depth,pos,hc.lower hk,c.upper] at h
  obtain ⟨pc,mem,ok,lowEq,highEq,off,sp,bx,bp,r12,r13,r14,r15⟩ := h
  have p := store_effect _ ok
  rw [lowEq,highEq,off,r15,factor,hc.factor hk] at p
  unfold IndexResult record at p ⊢
  rw [pc,mem,sp,bx,bp,r12,r13,r14,r15,BitVec.add_assoc] at p
  exact p

#print axioms indices_correct
end Crypto.Kzg.G1Fft.X86_64
