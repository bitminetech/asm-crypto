import Proofs.KzgFft.X86Locate

namespace Crypto.Kzg.Fft.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.KzgBitReversal.X86_64 (signed_low_product)
set_option maxRecDepth 24000
set_option maxHeartbeats 4200000

def record (s : Cpu) (lo hi : Val) : Mem :=
  let sp := s.regs.get .rsp
  let start := s.regs.get .rbx
  (s.mem.writeSize .q (sp + 40#64) ((lo <<< 5) + start)).writeSize .q (sp + 48#64) ((hi <<< 5) + start)

def IndexResult (s t : Cpu) (lo hi root : Val) (width : Nat) : Prop :=
  t.rip = s.rip + BitVec.ofNat 64 width ∧ t.mem = record s lo hi ∧ t.ms = none ∧
  t.regs.get .rax = root ∧ t.regs.get .rsp = s.regs.get .rsp ∧ t.regs.get .rbx = s.regs.get .rbx ∧
  t.regs.get .rbp = s.regs.get .rbp ∧ t.regs.get .r12 = s.regs.get .r12 ∧
  t.regs.get .r13 = s.regs.get .r13 ∧ t.regs.get .r14 = s.regs.get .r14 ∧ t.regs.get .r15 = s.regs.get .r15

private theorem product_step (s : Cpu) (live : s.ms = none) :
    let out := step ⟨.imulr .q .rax (.reg .r10) none,4⟩ s
    out = {s with regs := s.regs.set .rax (s.regs.get .rax * s.regs.get .r10), rip := s.rip + 4#64, flags := out.flags, oracle := out.oracle} := by
  simp (config := {decide := true}) [step,Cpu.stopped,live,Op.lockIllegal,Cpu.readOperand,Cpu.getReg,
    signed_low_product,imulrEncodable,Cpu.undefBit,Cpu.setFlags,Cpu.setReg,Cpu.setRip]

theorem store_effect (s : Cpu) (live : s.ms = none) :
    IndexResult s (execute storePair s) (s.regs.get .r9) (s.regs.get .r11)
      (s.regs.get .r15 * s.regs.get .r10) 31 := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [storePair,indicesOps,List.drop_succ_cons,List.drop_zero,execute,List.foldl_cons,List.foldl_nil]
  rw [step_shift_reg_nonzero .shl .q .r9 _ live (by decide),
    step_add_reg_reg .q .r9 _ (by exact live),step_mov_mem_reg .q _ .r9 (by exact live) rfl,
    step_shift_reg_nonzero .shl .q .r11 _ (by exact live) (by decide),
    step_add_reg_reg .q .r11 _ (by exact live),step_mov_mem_reg .q _ .r11 (by exact live) rfl,
    step_mov_reg_reg .q .rax _ (by exact live),product_step _ (by exact live)]
  simp (config := {decide := true}) [IndexResult,record,Cpu.getReg,Cpu.setFlags,Cpu.setReg,
    Cpu.setRip,Cpu.undefBit,Flags.shiftCount,Flags.addResult,Value.writeView,Value.trunc,Size.mask,
    full,live,BitVec.add_assoc,Ea.offset,Scale.toVal,Regs.get_set_same,Regs.get_set_ne,fromReg,Ea.addr]

theorem indices_correct (s : Cpu) (live : s.ms = none) (d j m : Nat) (hd : d < 59) (hj : j < 2^64)
    (depth : s.regs.get .r14 = BitVec.ofNat 64 d) (pos : index s = BitVec.ofNat 64 j)
    (factor : s.regs.get .r15 = BitVec.ofNat 64 m) :
    IndexResult s (execute indices s) (BitVec.ofNat 64 (low (2^d) j))
      (BitVec.ofNat 64 (high (2^d) j)) (BitVec.ofNat 64 (twiddle m (2^d) j)) 74 := by
  rw [indices_bytes,show indicesOps = locate ++ storePair from (List.take_append_drop 12 indicesOps).symm,
    execute_append]
  have h := locate_effect s live
  dsimp only at h
  rw [depth,pos,word_nat (show d < 2^64 by omega),Nat.mod_eq_of_lt (show d < 64 by omega),
    Nat.mod_eq_of_lt (show d+1 < 64 by omega),low_word hj (by omega),high_word] at h
  obtain ⟨pc,mem,ok,lowEq,highEq,off,sp,bx,bp,r12,r13,r14,r15⟩ := h
  have p := store_effect _ ok
  rw [lowEq,highEq,off,r15,factor,twiddle_word m hj (by omega)] at p
  unfold IndexResult record at p ⊢
  rw [pc,mem,sp,bx,bp,r12,r13,r14,r15,BitVec.add_assoc] at p
  exact p

#print axioms indices_correct
end Crypto.Kzg.Fft.X86_64
