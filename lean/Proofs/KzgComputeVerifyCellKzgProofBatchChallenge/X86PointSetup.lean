import Proofs.KzgFrMul.X86SignedLow
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Metadata
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Pointers

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 23000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.Kzg.FrMul.X86_64 (imul_low)
open Crypto.ChaCha20.X86_64 (execute fromReg)

structure PointSetup (s u : Cpu) (b : Buffers) (item : ListBuffer) (i len : Nat)
    (memory : Arm64.Memory) : Prop where
  pc : u.rip = s.rip + BitVec.ofNat 64 len
  stack : u.regs.get .rsp = s.regs.get .rsp
  input : u.regs.get .rdi = (item.item 48 i).base
  point : u.regs.get .rsi = b.point.base
  written : byteView u.mem = memory
  live : u.ms = none
  direction : u.flags.df = s.flags.df
  saved0 : u.regs.get .rbx = s.regs.get .rbx
  saved1 : u.regs.get .rbp = s.regs.get .rbp
  saved2 : u.regs.get .r12 = s.regs.get .r12
  saved3 : u.regs.get .r13 = s.regs.get .r13
  saved4 : u.regs.get .r14 = s.regs.get .r14
  saved5 : u.regs.get .r15 = s.regs.get .r15

theorem commitArgs_effect (s : Cpu) (b : Buffers) (q : Request) (i : Nat)
    (live : s.ms = none)
    (ptr : s.regs.get .rbx = b.commitments.data)
    (place : s.regs.get .r15 = b.request.base)
    (cursor : s.regs.get .rax = BitVec.ofNat 64 i) :
    PointSetup s (execute commitArgs s) b b.commitments i 19
      (b.insert q.m i (byteView s.mem)) := by
  rw [commitArgs_bytes]
  have address : BitVec.ofNat 64 i * 48#64 + b.commitments.data = (b.commitments.item 48 i).base :=
    b.commitments.scaled i 48
  simp only [commitArgsOps,execute,List.foldl_cons,List.foldl_nil]
  rw [step_imulr .q .rdi (.reg .rax) (some 48#64) live (by decide) rfl]
  dsimp only
  rw [step_add_reg_reg _ .rdi .rbx (by exact live),
    step_mov_mem_reg _ _ _ (by exact live) rfl,
    step_lea _ _ _ (by exact live) rfl]
  constructor <;> simp (config := {decide := true}) [Cpu.getReg,Cpu.readOperand,Value.trunc_q,
    Value.writeView_q,fromReg,Ea.offset,Regs.get_set_same,Regs.get_set_ne,imul_low,
    Flags.addResult,Flags.add,Flags.fromResult,Flags.mulFlags,BitVec.add_assoc,
    live,ptr,place,cursor,address,b.point_base,Ea.addr,Scale.toVal,byteView_write64,
    Buffers.insert,b.indexed_slot q.m i]

theorem proofArgs_effect (s : Cpu) (b : Buffers) (i : Nat)
    (live : s.ms = none)
    (ptr : s.regs.get .r14 = b.proofs.data)
    (place : s.regs.get .r15 = b.request.base)
    (cursor : s.regs.get .rax = BitVec.ofNat 64 i) :
    PointSetup s (execute proofArgs s) b b.proofs i 11
      (byteView s.mem) := by
  rw [proofArgs_bytes]
  have address : BitVec.ofNat 64 i * 48#64 + b.proofs.data = (b.proofs.item 48 i).base :=
    b.proofs.scaled i 48
  simp only [proofArgsOps,execute,List.foldl_cons,List.foldl_nil]
  rw [step_imulr .q .rdi (.reg .rax) (some 48#64) live (by decide) rfl]
  dsimp only
  rw [step_add_reg_reg _ .rdi .r14 (by exact live),
    step_lea _ _ _ (by exact live) rfl]
  constructor <;> simp (config := {decide := true}) [Cpu.getReg,Cpu.readOperand,Value.trunc_q,
    Value.writeView_q,fromReg,Ea.offset,Regs.get_set_same,Regs.get_set_ne,imul_low,
    Flags.addResult,Flags.add,Flags.fromResult,Flags.mulFlags,BitVec.add_assoc,
    live,ptr,place,cursor,address,b.point_base]

#print axioms commitArgs_effect
#print axioms proofArgs_effect
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
