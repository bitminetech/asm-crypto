import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Capacity
import Proofs.KzgComputeChallenge.X86Entry

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.HMACSHA256.X86_64 (saveSlots saveRegister run_save_registers)

def saveCode : List Instr :=
  (saveSlots.map (fun (r, len) => ⟨.push .q (.reg r), len⟩)) ++ [⟨.bin .sub .q (.reg .rsp) (.imm 24), 4⟩]

def framed (s : Cpu) : Cpu :=
  let pushed := saveSlots.foldl saveRegister s
  {pushed with
    regs := pushed.regs.set .rsp (pushed.regs.get .rsp - 24#64)
    flags := Flags.sub .q (pushed.regs.get .rsp) 24#64 pushed.flags
    rip := pushed.rip + 4#64}

theorem frame_effect (s : Cpu) (live : s.ms = none) : execute saveCode s = framed s := by
  have pushes := run_save_registers saveSlots s live
  change execute (saveSlots.map (fun (r, len) => ⟨.push .q (.reg r), len⟩)) s = _ at pushes
  rw [saveCode, execute_append, pushes]
  let p := saveSlots.foldl saveRegister s
  have active : p.ms = none := live
  change step ⟨.bin .sub .q (.reg .rsp) (.imm 24), 4⟩ p = _
  rw [step_sub_reg_imm _ _ _ active, Value.writeView_q, Value.trunc_q]
  simp [Cpu.getReg, Flags.subResult, framed, p, Value.trunc_q]

theorem framed_pc (s : Cpu) : (framed s).rip = s.rip + 14#64 := by
  simp only [framed, saveSlots, List.foldl_cons, List.foldl_nil, saveRegister, BitVec.add_assoc]
  rfl

theorem framed_stack (s : Cpu) : (framed s).regs.get .rsp = s.regs.get .rsp - 72#64 := by
  simp only [framed, saveSlots, List.foldl_cons, List.foldl_nil, saveRegister, Regs.get_set_same, BitVec.sub_sub]
  rfl

def capture := (enterOps.drop 7).take 11

theorem entry_split : enter ++ capacity =
    saveCode ++ (capture ++ (enter.drop 18 ++ capacity)) := by
  rw [enter_bytes]
  rfl

theorem entry_run (s : Cpu) (live : s.ms = none) :
    execute (enter ++ capacity) s = guardRun (execute capture (framed s)) := by
  rw [entry_split, execute_append, frame_effect s live, execute_append]
  rfl

def firstCount (s : Cpu) := s.mem.readSize .q (s.regs.get .rdi + 16#64)
def keepFirst (s : Cpu) := s.mem.writeSize .q (s.regs.get .rsp) (firstCount s)
def secondCount (s : Cpu) := (keepFirst s).readSize .q (s.regs.get .rsi + 16#64)
def keepBoth (s : Cpu) := (keepFirst s).writeSize .q (s.regs.get .rsp + 8#64) (secondCount s)

structure Captured (s u : Cpu) : Prop where
  pc : u.rip = s.rip + 38#64
  stack : u.regs.get .rsp = s.regs.get .rsp
  memory : u.mem = keepBoth s
  live : u.ms = none
  commitments : u.regs.get .rbx = s.regs.get .rdi
  commitmentIndices : u.regs.get .rbp = s.regs.get .rsi
  cellIndices : u.regs.get .r12 = s.regs.get .rdx
  cells : u.regs.get .r13 = s.regs.get .rcx
  proofs : u.regs.get .r14 = s.regs.get .r8
  dest : u.regs.get .r15 = s.regs.get .r9
  counts : u.regs.get .rax = firstCount s + secondCount s

theorem capture_effect (s : Cpu) (live : s.ms = none) : Captured s (execute capture s) := by
  simp only [capture,enterOps,List.drop_succ_cons,List.drop_zero,List.take_succ_cons,List.take_zero,
    execute,List.foldl_cons,List.foldl_nil]
  constructor <;> simp (config := {decide := true}) [step,Cpu.stopped,live,
    Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.setRip,Cpu.setFlags,Cpu.readMem,Cpu.writeMem,
    fromReg,Regs.get_set_same,Regs.get_set_ne,Cpu.getReg,Ea.addr,Ea.offset,Value.trunc_q,
    Value.writeView_q,Flags.addResult,BitVec.add_assoc,keepBoth,keepFirst,firstCount,secondCount]

#print axioms entry_run
#print axioms capture_effect
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
