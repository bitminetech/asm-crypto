import Proofs.KzgRecoverCellsAndKzgProofs.X86ProductOps

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Products
open Crypto.Baseline (Address)
open Pointwise (Stage)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Blocks (Context Installed Path)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.CellChallenge.X86_64 (eventsFor observes)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.ChaCha20.X86_64 (fromReg)

open Crypto.Poly1305.X86_64 (loadWord load_word_effect)

open FactorCall (Keep)

def index (s : Cpu) := s.mem.readSize .q (s.regs.get .rsp + 8#64)

def left (b : Stage) (s : Cpu) := match b with
  | .times => s.regs.get .r13 + (index s <<< 5) + 1048576#64
  | .quotient => s.regs.get .r13 + (index s <<< 5) + 262144#64

def right (b : Stage) (s : Cpu) := match b with
  | .times => s.regs.get .r13 + (index s <<< 5) + 262144#64
  | .quotient => s.regs.get .r13 + (index s <<< 5) + 1310720#64

def dest (s : Cpu) := s.regs.get .r13 + 1582112#64

def args (c : Context) (b : Stage) (s : Cpu) := execute (code c.adx b) s

theorem setup (c : Context) (b : Stage) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = c.base + BitVec.ofNat 64 (offset b)) :
    let t := args c b s
    Keep s t ∧ t.mem = s.mem ∧ t.rip = c.base + BitVec.ofNat 64 (call c.adx b).1 ∧
    t.regs.get .rdi = left b s ∧
    t.regs.get .rsi = right b s ∧
    t.regs.get .rdx = dest s := by
  cases b <;> simp only [args,code,execute,List.foldl_cons,List.foldl_nil]
  all_goals simp (disch := first | exact live | decide | rfl) only [step_lea,load_word_effect,step_shift_reg_nonzero]
  all_goals simp (config := {decide := true}) [Keep,left,right,dest,index,Cpu.getReg,Value.trunc_q,Value.writeView_q,
    Regs.get_set_ne,Regs.get_set_same,fromReg,Ea.offset,Scale.toVal,Flags.shiftCount,pc,live,offset,call,BitVec.add_assoc]

theorem same_log (c : Context) (b : Stage) (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    Crypto.Kzg.CellChallenge.X86_64.eventsFor (code c.adx b) s = Crypto.Kzg.CellChallenge.X86_64.eventsFor (code c.adx b) t := by
  cases b <;> simp only [code,eventsFor]
  all_goals simp (disch := first | exact ls | exact lt | decide | rfl) only [step_lea,load_word_effect,step_shift_reg_nonzero]
  all_goals simp (config := {decide := true}) [observes,localAccesses,dataAccesses,operandAccess,Ea.addr,Ea.offset,loadWord,fromReg,Size.bytes,pc,sp]

#print axioms setup
#print axioms same_log
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Products
