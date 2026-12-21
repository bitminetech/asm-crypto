import Proofs.KzgRecoverCellsAndKzgProofs.X86ScatterLookup

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Scatter
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Transform (Keep)
open Crypto.Kzg.CellChallenge.X86_64 (eventsFor observes)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)

def args (s : Cpu) := execute (code .args) s
def dest (s : Cpu) := s.regs.get .r13 + 262144#64 + (s.regs.get .rdi <<< 11)
def source (s : Cpu) := s.regs.get .r13 + (s.regs.get .rdx <<< 11)

theorem args_effect (s : Cpu) (live : s.ms = none) :
    let t := args s
    Keep s t ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    t.rip = s.rip + 29#64 ∧ t.regs.get .rdx = s.regs.get .rdx ∧
    t.regs.get .rdi = dest s ∧ t.regs.get .rsi = source s ∧
    t.regs.get .rcx = 2048#64 := by
  simp only [args,execute,code,List.foldl_cons,List.foldl_nil]
  simp (disch := first | exact live | decide | rfl) only [
    step_shift_reg_nonzero,step_lea,step_mov_reg_reg,step_mov_reg_imm]
  simp (config := {decide := true}) [dest,source,Keep,Regs.get_set_ne,
    Cpu.getReg,Value.trunc_q,Flags.shiftCount,live,Value.writeView,
    Ea.offset,Scale.toVal,BitVec.add_assoc]
  constructor
  · rfl
  · bv_omega

theorem args_trace (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) :
    rangeEvents (code .args) s = rangeEvents (code .args) t := by
  rw [← log,← log]
  simp only [code,eventsFor]
  simp (disch := first | exact ls | exact lt | decide | rfl) only [
    step_shift_reg_nonzero,step_lea,step_mov_reg_reg]
  simp (config := {decide := true}) [observes,localAccesses,dataAccesses,operandAccess,pc]

#print axioms args_effect
#print axioms args_trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Scatter
