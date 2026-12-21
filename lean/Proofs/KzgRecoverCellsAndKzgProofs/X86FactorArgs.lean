import Proofs.KzgRecoverCellsAndKzgProofs.X86FactorOps

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.FactorCall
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

open Crypto.Poly1305.X86_64 (loadWord load_word_effect)

def Keep (s t : Cpu) :=
  t.regs.get .rsp = s.regs.get .rsp ∧
  t.regs.get .rbx = s.regs.get .rbx ∧
  t.regs.get .rbp = s.regs.get .rbp ∧
  t.regs.get .r12 = s.regs.get .r12 ∧
  t.regs.get .r13 = s.regs.get .r13 ∧
  t.regs.get .r14 = s.regs.get .r14 ∧
  t.regs.get .r15 = s.regs.get .r15 ∧
  t.ms = s.ms

def args (c : Context) (b : Step) (s : Cpu) := execute (code c.adx b) s

theorem setup (c : Context) (b : Step) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = c.base + BitVec.ofNat 64 (offset b)) :
    let t := args c b s
    Keep s t ∧ t.mem = s.mem ∧ t.rip = c.base + BitVec.ofNat 64 (call c.adx b).1 ∧
    t.regs.get .rdi = (match b with
      | .mul => s.regs.get .r13 + (s.mem.readSize .q (s.regs.get .rsp + 16#64) <<< 5) + 1576960#64 | .sub => s.regs.get .r13 + (s.mem.readSize .q (s.regs.get .rsp + 16#64) <<< 5) + 1576960#64 - 32#64
      | .last => s.regs.get .r13 + 1576960#64 | .neg => s.regs.get .r13 + 1582112#64) ∧
    t.regs.get .rsi = (match b with
      | .mul => s.regs.get .r13 + 1582080#64 | .sub => s.regs.get .r13 + 1582112#64
      | .last => s.regs.get .r12 | .neg => s.regs.get .r13 + 1576960#64) ∧
    (b ≠ .neg → t.regs.get .rdx = (match b with | .sub => s.regs.get .r13 + (s.mem.readSize .q (s.regs.get .rsp + 16#64) <<< 5) + 1576960#64 | _ => s.regs.get .r13 + 1582112#64)) := by
  cases b <;> simp only [args,code,execute,List.foldl_cons,List.foldl_nil]
  all_goals simp (disch := first | exact live | decide | rfl) only [step_mov_reg_reg,step_lea,load_word_effect,step_shift_reg_nonzero]
  all_goals simp (config := {decide := true}) [Keep,Cpu.getReg,Value.trunc_q,Value.writeView_q,
    Regs.get_set_ne,Regs.get_set_same,fromReg,Ea.offset,Scale.toVal,Flags.shiftCount,pc,live,offset,call,BitVec.add_assoc]
  all_goals bv_omega

theorem same_log (c : Context) (b : Step) (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    Crypto.Kzg.CellChallenge.X86_64.eventsFor (code c.adx b) s = Crypto.Kzg.CellChallenge.X86_64.eventsFor (code c.adx b) t := by
  cases b <;> simp only [code,eventsFor]
  all_goals simp (disch := first | exact ls | exact lt | decide | rfl) only [step_mov_reg_reg,step_lea,load_word_effect,step_shift_reg_nonzero]
  all_goals simp (config := {decide := true}) [observes,localAccesses,dataAccesses,operandAccess,Ea.addr,Ea.offset,loadWord,fromReg,Regs.get_set_ne,Size.bytes,pc,sp]

#print axioms setup
#print axioms same_log
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.FactorCall
