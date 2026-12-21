import Proofs.KzgRecoverCellsAndKzgProofs.X86ReciprocalOps

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 17000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Inverting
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

def values (s : Cpu) := s.regs.get .r13 + 1048576#64

def order (c : Context) := c.base + 1464#64

def table (s : Cpu) := s.regs.get .r13 + 1310720#64

def Keep (s t : Cpu) :=
  t.regs.get .rsp = s.regs.get .rsp ∧
  t.regs.get .rbx = s.regs.get .rbx ∧
  t.regs.get .rbp = s.regs.get .rbp ∧
  t.regs.get .r12 = s.regs.get .r12 ∧
  t.regs.get .r13 = s.regs.get .r13 ∧
  t.regs.get .r14 = s.regs.get .r14 ∧
  t.regs.get .r15 = s.regs.get .r15 ∧
  t.ms = s.ms

def args (c : Context) (s : Cpu) := execute (code c.adx) s

theorem setup (c : Context) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = c.base + BitVec.ofNat 64 (offset)) :
    let t := args c s
    Keep s t ∧ t.mem = s.mem ∧ t.rip = c.base + BitVec.ofNat 64 (call c.adx).1 ∧
    t.regs.get .rdi = values s ∧
    t.regs.get .rsi = order c ∧
    t.regs.get .rdx = table s := by
  simp only [args,code,fromReg,execute,List.foldl_cons,List.foldl_nil]
  simp (disch := first | exact live | rfl) only [step_lea]
  simp (config := {decide := true}) [Keep,Value.writeView_q,
    Regs.get_set_ne,Regs.get_set_same,Ea.offset,live,table,BitVec.add_assoc,pc,values,order,offset,call]

theorem same_log (c : Context) (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) :
    Crypto.Kzg.CellChallenge.X86_64.eventsFor (code c.adx) s = Crypto.Kzg.CellChallenge.X86_64.eventsFor (code c.adx) t := by
  simp only [code,fromReg,eventsFor]
  all_goals simp (disch := first | exact ls | exact lt | rfl) only [step_lea]
  all_goals simp (config := {decide := true}) [observes,localAccesses,dataAccesses,pc]

#print axioms setup
#print axioms same_log
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Inverting
