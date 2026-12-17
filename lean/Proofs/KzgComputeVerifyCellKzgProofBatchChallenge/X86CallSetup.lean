import Proofs.KzgFrMul.X86SignedLow
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86PointSetup
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Pointers

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 23000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.X86_64 (byteView byteView_write64)

open Crypto.ChaCha20.X86_64 (execute fromReg)

open Crypto.Baseline (Address)

structure CallSetup (s u : Cpu) (len : Nat) (input output : Address) : Prop where
  pc : u.rip = s.rip + BitVec.ofNat 64 len
  stack : u.regs.get .rsp = s.regs.get .rsp
  first : u.regs.get .rdi = input
  second : u.regs.get .rsi = output
  unchanged : u.mem = s.mem
  live : u.ms = none
  direction : u.flags.df = s.flags.df
  saved0 : u.regs.get .rbx = s.regs.get .rbx
  saved1 : u.regs.get .rbp = s.regs.get .rbp
  saved2 : u.regs.get .r12 = s.regs.get .r12
  saved3 : u.regs.get .r13 = s.regs.get .r13
  saved4 : u.regs.get .r14 = s.regs.get .r14
  saved5 : u.regs.get .r15 = s.regs.get .r15

theorem indicesArgs_effect (s : Cpu) (b : Buffers)
    (live : s.ms = none)
    (ptr : s.regs.get .r12 = b.cellIndices.data) :
    CallSetup s (execute indicesArgs s) 8 b.cellIndices.data (s.regs.get .rsp + 8#64) := by
  rw [indicesArgs_bytes]
  simp only [indicesArgsOps,execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_reg _ _ _ live,step_lea _ _ _ (by exact live) rfl]
  constructor
  all_goals simp (config := {decide := true}) [Cpu.getReg,Value.trunc_q,Value.writeView_q,
    fromReg,Ea.offset,Regs.get_set_same,Regs.get_set_ne,BitVec.add_assoc,live,ptr]

theorem encodeArgs_effect (s : Cpu) (b : Buffers)
    (live : s.ms = none)
    (place : s.regs.get .r15 = b.request.base)
    (ptr : s.mem.readSize .q (s.regs.get .rsp + 80#64) = b.challenge) :
    CallSetup s (execute encodeArgs s) 9 b.field.base (b.challenge) := by
  rw [encodeArgs_bytes]
  simp only [encodeArgsOps,execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_mem _ _ _ live rfl,step_lea _ _ _ (by exact live) rfl]
  constructor
  all_goals simp (config := {decide := true}) [Value.writeView_q,
    fromReg,Ea.offset,Regs.get_set_same,Regs.get_set_ne,BitVec.add_assoc,live,ptr,place,b.field_base,Ea.addr]

theorem parseArgs_effect (s : Cpu) (b : Buffers) (base : Address) (i : Nat)
    (live : s.ms = none)
    (place : s.regs.get .r15 = b.request.base)
    (ptr : s.regs.get .r13 = b.cells.data)
    (cursor : s.regs.get .rax = BitVec.ofNat 64 i)
    (pc : s.rip = base + 381#64) :
    CallSetup s (execute parseArgs s) 24 (b.cells.item 2048 i).base (base + BitVec.ofInt 64 x86CountDelta) ∧
      (execute parseArgs s).regs.get .rdx = b.values.base := by
  rw [parseArgs_bytes]
  have address : b.cells.data + (BitVec.ofNat 64 i <<< 11) = (b.cells.item 2048 i).base :=
    b.cells.shifted i 11
  have reversed : (BitVec.ofNat 64 i <<< 11) + b.cells.data = (b.cells.item 2048 i).base :=
    (BitVec.add_comm _ _).trans address
  simp only [parseArgsOps,execute,List.foldl_cons,List.foldl_nil]
  rw [step_lea _ .rdx _ live rfl,step_mov_reg_reg _ _ _ (by exact live),
    step_shift_reg_nonzero .shl .q _ _ (by exact live) (by decide),
    step_add_reg_reg .q _ _ (by exact live),step_lea _ .rsi _ (by exact live) rfl]
  refine ⟨?_,?_⟩
  constructor
  all_goals simp (config := {decide := true}) [Cpu.getReg,Value.trunc_q,Value.writeView_q,
    fromReg,Ea.offset,Regs.get_set_same,Regs.get_set_ne,BitVec.add_assoc,live,ptr,place,cursor,reversed,b.values_base,
    Flags.addResult,Flags.add,Flags.fromResult,Flags.shiftCount,x86CountDelta,pc]
  rfl

#print axioms indicesArgs_effect
#print axioms encodeArgs_effect
#print axioms parseArgs_effect
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
