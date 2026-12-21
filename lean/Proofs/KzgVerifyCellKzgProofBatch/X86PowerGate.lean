import Proofs.KzgVerifyCellKzgProofBatch.X86PowerOps

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Powers
open Blocks (Context Installed)
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsAggregate.X86_64 (parse_test parseTested)
open Crypto.Kzg.BatchImages.X86_64 (record)

def checkedStatus (s : Cpu) := execute (code .status) s
def checkedCount (s : Cpu) := execute (code .empty) s

theorem status_effect (s : Cpu) (live : s.ms = none) (ok : s.regs.get .rax = 0) :
    Arrays.Keep s (checkedStatus s) ∧ (checkedStatus s).mem = s.mem ∧
    (checkedStatus s).rip = s.rip + 9#64 := by
  have taken : Cc.ne.eval (parseTested s).flags = false := by
    simp [parseTested,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc_q,ok]
  simp only [checkedStatus,code,execute,List.foldl_cons,List.foldl_nil,parse_test _ live]
  rw [step_jcc _ _ (by exact live) (fun cond => by simp [taken] at cond),taken]
  simp (config := {decide := true}) [Arrays.Keep,parseTested,BitVec.add_assoc]

private theorem compared (s : Cpu) (live : s.ms = none) :
    X86.step ⟨.bin .cmp .q (.mem (fromReg .rsp 112)) (.imm 0),6⟩ s =
      {s with flags := Flags.sub .q (Rows.count s) 0 s.flags, rip := s.rip + 6#64} := by
  simp (config := {decide := true}) [X86.step,Cpu.stopped,live,Cpu.readOperand,Cpu.readMem,
    Value.trunc_q,Cpu.setFlags,Cpu.setRip,Rows.count,fromReg,Ea.addr,Ea.offset,BitVec.add_comm]

theorem count_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 110#64) = true) :
    Arrays.Keep s (checkedCount s) ∧ (checkedCount s).mem = s.mem ∧
    (checkedCount s).rip = s.rip + if Rows.count s = 0 then 110#64 else 8#64 := by
  simp only [checkedCount,code,execute,List.foldl_cons,List.foldl_nil,compared _ live]
  rw [step_jcc _ _ (by exact live) (fun _ => by simp only [BitVec.add_assoc];exact target)]
  by_cases zero : Rows.count s = 0#64 <;>
    simp (config := {decide := true}) [Arrays.Keep,Cc.eval,Flags.sub,Flags.subResult,Flags.fromResult,
      Value.isZero,Value.trunc_q,BitVec.add_assoc,zero]

#print axioms status_effect
#print axioms count_effect
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Powers
