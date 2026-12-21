import Proofs.KzgRecoverCellsAndKzgProofs.X86TransformOps

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Transform
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Blocks (Context Installed Path)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.CellChallenge.X86_64 (eventsFor observes)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.ChaCha20.X86_64 (fromReg)

def Keep (s t : Cpu) :=
  t.regs.get .rsp = s.regs.get .rsp ∧
  t.regs.get .rbx = s.regs.get .rbx ∧
  t.regs.get .rbp = s.regs.get .rbp ∧
  t.regs.get .r12 = s.regs.get .r12 ∧
  t.regs.get .r13 = s.regs.get .r13 ∧
  t.regs.get .r14 = s.regs.get .r14 ∧
  t.regs.get .r15 = s.regs.get .r15 ∧
  t.ms = s.ms

def order (c : Context) : Step → Address
  | .roots => c.base + 1464#64
  | .reverse => c.base + (if c.adx then 12848#64 else 12960#64)
  | .reduced => c.base + 1448#64

def args (c : Context) (b : Step) (s : Cpu) := execute (code c.adx b) s

theorem setup (c : Context) (b : Step) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = c.base + BitVec.ofNat 64 (offset b)) :
    let t := args c b s
    Keep s t ∧ t.mem = s.mem ∧ t.rip = c.base + BitVec.ofNat 64 (call c.adx b).1 ∧
    t.regs.get .rdi = (match b with | .roots | .reduced => order c b | .reverse => s.regs.get .r13 + 262144#64) ∧
    t.regs.get .rsi = (match b with | .roots => s.regs.get .r13 + 524288#64 | .reduced => s.regs.get .r13 + 1572864#64 | .reverse => order c b) ∧
    (b = .reverse → t.regs.get .rdx = order c b + 8#64) := by
  cases b <;> simp only [args,code,fromReg,execute,List.foldl_cons,List.foldl_nil]
  all_goals simp (disch := first | exact live | rfl) only [step_mov_reg_reg,step_lea]
  all_goals cases e : c.adx <;> simp (config := {decide := true}) [Keep,Cpu.getReg,Value.trunc_q,Value.writeView_q,
    Regs.get_set_ne,Regs.get_set_same,Ea.offset,pc,live,e,order,offset,call,BitVec.add_assoc]

theorem same_log (c : Context) (b : Step) (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) :
    Crypto.Kzg.CellChallenge.X86_64.eventsFor (code c.adx b) s = Crypto.Kzg.CellChallenge.X86_64.eventsFor (code c.adx b) t := by
  cases b <;> simp only [code,fromReg,eventsFor]
  all_goals simp (disch := first | exact ls | exact lt | rfl) only [step_mov_reg_reg,step_lea]
  all_goals simp (config := {decide := true}) [observes,localAccesses,dataAccesses,operandAccess,pc]

#print axioms setup
#print axioms same_log
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Transform
