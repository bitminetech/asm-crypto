import Proofs.KzgFft.HalfWord
import Proofs.KzgFft.X86Copy
import Proofs.KzgFft.X86Indices

namespace Crypto.Kzg.Fft.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute)

set_option maxRecDepth 22000
set_option maxHeartbeats 3500000

set_option linter.unusedSimpArgs false
open Crypto.Poly1305.X86_64 (step_add_operand)
open Crypto.ChaCha20.X86_64 (fromReg)

open Crypto.P256.ModAdd.ARM64 (WriteBlock writeLimbs wordAt)
open Crypto.HMACSHA256.ARM64 (writeWords)

def Written (s t : Cpu) (k : Nat) : Prop :=
  t.ms = none ∧ t.rip = s.rip + 37#64 ∧
  Crypto.X86_64.byteView t.mem = writeLimbs (Crypto.X86_64.byteView s.mem) (s.regs.get .rsp) (halfWords k) ∧
  t.regs.get .rsp = s.regs.get .rsp ∧
  t.regs.get .rbx = s.regs.get .rbx ∧
  t.regs.get .rbp = s.regs.get .rbp ∧
  t.regs.get .r12 = s.regs.get .r12 ∧
  t.regs.get .r13 = s.regs.get .r13 ∧
  t.regs.get .r14 = s.regs.get .r14 ∧
  t.regs.get .r15 = s.regs.get .r15

theorem half_effect (s : Cpu) (k : Nat) (bound : k < 59) (depth : s.regs.get .r14 = BitVec.ofNat 64 k)
    (live : s.ms = none) : Written s (execute halfWrite s) k := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [halfWrite_bytes,halfWriteOps,execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_imm .d .rcx _ live,step_sub_reg_reg _ _ _ (by exact live),
    step_mov_reg_imm .d .rax _ (by exact live),shift_effect _ .shl .rax (by exact live),
    step_xor_reg_reg _ _ _ (by exact live),
    step_mov_mem_reg .q (fromReg .rsp 0#64) _ (by exact live) rfl,
    step_mov_mem_reg .q (fromReg .rsp 8#64) _ (by exact live) rfl,
    step_mov_mem_reg .q (fromReg .rsp 16#64) _ (by exact live) rfl,
    step_mov_mem_reg .q (fromReg .rsp 24#64) _ (by exact live) rfl]
  simp (config := {decide := true}) [Written,Cpu.getReg,Flags.shiftCount,Flags.subResult,Value.writeView,
    Value.trunc,Size.mask,full,live,BitVec.add_assoc,Ea.offset,Regs.get_set_same,Regs.get_set_ne,
    fromReg,Ea.addr,Crypto.X86_64.byteView_write64,writeLimbs,wordAt,writeWords,halfWords,depth,high_limb bound]

  congr 1
  simpa using high_limb bound

#print axioms half_effect
end Crypto.Kzg.Fft.X86_64
