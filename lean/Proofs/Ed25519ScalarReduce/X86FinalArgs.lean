import Proofs.Ed25519ScalarReduce.X86Arguments
import Proofs.KzgFrMul.X86Operands
import Proofs.KzgFrMul.X86Replay

namespace Crypto.Ed25519.ScalarReduce.X86_64

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append step_mov)
open Crypto.Kzg.FrMul.X86_64 (DataGrants DataPermitted dataAccesses data_grants_append)

private def storeLiteral (off value : Val) : Instr :=
  ⟨.mov .q (.mem {base := some .rsp, disp := off}) (.imm value), 9⟩

def writeOne : List Instr := [storeLiteral 32 1, storeLiteral 40 0, storeLiteral 48 0, storeLiteral 56 0]
def finalPointers : List Instr := [move .rdi .rsp, addr .rsi .rsp 32 5, move .rdx .rbp, move .rcx .rbx]

theorem final_args_split : finalArgs = writeOne ++ finalPointers := rfl

def oneMemory (s : Cpu) : Mem :=
  let p := s.regs.get .rsp
  s.mem.writeSize .q (p + 32#64) 1 |>.writeSize .q (p + 40#64) 0
    |>.writeSize .q (p + 48#64) 0 |>.writeSize .q (p + 56#64) 0

private theorem store_step (s : Cpu) (off value : Val) (live : s.ms = none) :
    step (storeLiteral off value) s =
      {s with mem := s.mem.writeSize .q (s.regs.get .rsp + off) value, rip := s.rip + 9#64} := by
  simp [storeLiteral, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Operand.locked, Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.writeMem, Ea.addr, Ea.offset,
    Value.trunc_q]

theorem write_one_effect (s : Cpu) (live : s.ms = none) :
    execute writeOne s = {s with mem := oneMemory s, rip := s.rip + 36#64} := by
  simp only [writeOne, execute, List.foldl_cons, List.foldl_nil, store_step, live, oneMemory, BitVec.add_assoc]
  rfl

theorem final_pointer_effect (s : Cpu) (live : s.ms = none) :
    ArgumentView s (execute finalPointers s) (s.regs.get .rsp) (s.regs.get .rsp + 32)
      (s.regs.get .rbp) (s.regs.get .rbx) := by
  simp only [finalPointers, move, addr, execute, run, List.foldl_cons, List.foldl_nil]
  rw [step_mov _ (.reg .rdi) (.reg .rsp) _ live rfl rfl]
  rw [step_lea .q .rsi _ (by exact live) rfl]
  rw [step_mov _ (.reg .rdx) (.reg .rbp) _ (by exact live) rfl rfl]
  rw [step_mov _ (.reg .rcx) (.reg .rbx) _ (by exact live) rfl rfl]
  constructor <;>
    simp (config := {decide := true}) [live, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg,
      Cpu.setReg, Cpu.setRip, Value.writeView_q, Value.trunc_q, Ea.offset, Regs.get_set_ne, Regs.get_set_same]

private theorem literal_observed (s : Cpu) (off value : Val) :
    dataAccesses s (storeLiteral off value) = some [⟨true, s.regs.get .rsp + off, 8⟩] := by
  simp [storeLiteral, dataAccesses, Crypto.P256.ModAdd.X86_64.dataAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset]

theorem final_arguments_granted (auth : Authority) (s : Cpu) (live : s.ms = none)
    (first : DataPermitted auth ⟨true, s.regs.get .rsp + 32#64, 8⟩)
    (second : DataPermitted auth ⟨true, s.regs.get .rsp + 40#64, 8⟩)
    (third : DataPermitted auth ⟨true, s.regs.get .rsp + 48#64, 8⟩)
    (fourth : DataPermitted auth ⟨true, s.regs.get .rsp + 56#64, 8⟩) : DataGrants auth finalArgs s := by
  have pointer (u : Cpu) : DataGrants auth finalPointers u :=
    ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  rw [final_args_split, data_grants_append]
  refine ⟨?_, pointer _⟩
  unfold writeOne
  refine ⟨⟨_, literal_observed _ _ _, fun _ h => List.mem_singleton.mp h ▸ first⟩, ?_⟩
  rw [store_step _ _ _ live]
  refine ⟨⟨_, literal_observed _ _ _, fun _ h => List.mem_singleton.mp h ▸ second⟩, ?_⟩
  rw [store_step _ _ _ (by exact live)]
  refine ⟨⟨_, literal_observed _ _ _, fun _ h => List.mem_singleton.mp h ▸ third⟩, ?_⟩
  rw [store_step _ _ _ (by exact live)]
  exact ⟨⟨_, literal_observed _ _ _, fun _ h => List.mem_singleton.mp h ▸ fourth⟩, trivial⟩

theorem write_one_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    Crypto.Kzg.FrMul.X86_64.observe writeOne s = Crypto.Kzg.FrMul.X86_64.observe writeOne t := by
  simp only [writeOne, Crypto.Kzg.FrMul.X86_64.observe, literal_observed, Option.getD_some,
    store_step, liveS, liveT, pc, sp]

end Crypto.Ed25519.ScalarReduce.X86_64
