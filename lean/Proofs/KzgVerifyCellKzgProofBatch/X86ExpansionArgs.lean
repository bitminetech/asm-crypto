import Proofs.KzgVerifyCellKzgProofBatch.X86ExpansionOps

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Expansion
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Blocks (Context Installed)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.CellChallenge.X86_64 (eventsFor observes)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)

def order (c : Context) : Step → Address
  | .roots => c.base + 3912#64
  | .reverse => c.base + (if c.adx then 15296#64 else 15408#64)

def args (c : Context) (b : Step) (s : Cpu) := execute (code c.adx b) s

theorem setup (c : Context) (b : Step) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = c.base + BitVec.ofNat 64 (offset b)) :
    let t := args c b s
    Arrays.Keep s t ∧ t.mem = s.mem ∧ t.rip = c.base + BitVec.ofNat 64 (call c.adx b).1 ∧
    t.regs.get .rdi = (match b with | .roots => order c b | .reverse => s.regs.get .r15) ∧
    t.regs.get .rsi = (match b with | .roots => s.regs.get .r15 | .reverse => order c b) ∧
    (b = .reverse → t.regs.get .rdx = order c b + 8#64) := by
  cases b <;> simp only [args,code,execute,List.foldl_cons,List.foldl_nil]
  all_goals simp (disch := first | exact live | rfl) only [step_mov_reg_reg,step_lea]
  all_goals cases e : c.adx <;> simp (config := {decide := true}) [Arrays.Keep,Cpu.getReg,Value.trunc_q,Value.writeView_q,
    Regs.get_set_ne,Regs.get_set_same,Ea.offset,pc,live,e,order,offset,call,BitVec.add_assoc]

theorem same_log (c : Context) (b : Step) (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) :
    Native.eventsFor (code c.adx b) s = Native.eventsFor (code c.adx b) t := by
  cases b
  · change eventsFor (code c.adx .roots) s = eventsFor (code c.adx .roots) t
    simp only [code,eventsFor]
    simp (disch := first | exact ls | exact lt | rfl) only [step_mov_reg_reg]
    simp (config := {decide := true}) [observes,localAccesses,dataAccesses,operandAccess,pc]
  change eventsFor (code c.adx .reverse) s = eventsFor (code c.adx .reverse) t
  simp only [code,eventsFor]
  simp (disch := first | exact ls | exact lt | rfl) only [step_mov_reg_reg,step_lea]
  simp (config := {decide := true}) [observes,localAccesses,dataAccesses,operandAccess,pc]

#print axioms setup
#print axioms same_log
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Expansion
