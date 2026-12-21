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

theorem lead_effect (s : Cpu) (active : s.ms = none) :
    let t := run .lead s
    (main t = main s ∧ t.ms = s.ms) ∧ t.mem = s.mem ∧
    t.rip = s.rip + 17#64 ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .rsi = s.regs.get .r13 + (index s <<< 5) + 1576960#64 := by
  simp only [run,code,execute,List.foldl_cons,List.foldl_nil]
  simp (disch := first | exact active | decide | rfl) only [load_word_effect,step_shift_reg_nonzero,step_lea]
  simp (config := {decide := true}) [main,bank,Value.trunc_q,Value.writeView_q,Cpu.getReg,
    Flags.shiftCount,Ea.offset,Regs.get_set_ne,Scale.toVal,index,BitVec.add_assoc]

theorem lead_trace (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    events .lead s = events .lead t := by
  simp only [events,code,rangeEvents]
  simp (disch := first | exact ls | exact lt | decide | rfl) only [load_word_effect,step_shift_reg_nonzero]
  simp (config := {decide := true}) [localAccesses,dataAccesses,operandAccess,pc,sp,loadWord,fromReg,Ea.addr,Ea.offset,Size.bytes]

#print axioms lead_effect
#print axioms lead_trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Factors
