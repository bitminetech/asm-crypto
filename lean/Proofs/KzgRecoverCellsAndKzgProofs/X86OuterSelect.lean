import Proofs.KzgRecoverCellsAndKzgProofs.X86OuterReverse

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Factors
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect)

theorem select_effect (s : Cpu) (active : s.ms = none) :
    let t := run .select s
    (main t = main s ∧ t.ms = s.ms) ∧ t.mem = s.mem ∧
    t.rip = s.rip + 19#64 ∧
    t.regs.get .r12 = s.regs.get .r13 + 1582080#64 ∧
    t.regs.get .rsi = s.regs.get .r13 + (s.regs.get .rsi <<< 5) + 1572864#64 := by
  simp only [run,code,execute,List.foldl_cons,List.foldl_nil]
  simp (disch := first | exact active | decide | rfl) only [step_shift_reg_nonzero,step_lea]
  simp (config := {decide := true}) [main,bank,Value.trunc_q,Value.writeView_q,Cpu.getReg,
    Flags.shiftCount,Ea.offset,Regs.get_set_ne,Scale.toVal,fromReg,BitVec.add_assoc]

theorem select_trace (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) :
    events .select s = events .select t := by
  simp only [events,code,rangeEvents]
  simp (disch := first | exact ls | exact lt | decide | rfl) only [step_lea,step_shift_reg_nonzero]
  simp (config := {decide := true}) [localAccesses,dataAccesses,operandAccess,pc]

#print axioms select_effect
#print axioms select_trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Factors
