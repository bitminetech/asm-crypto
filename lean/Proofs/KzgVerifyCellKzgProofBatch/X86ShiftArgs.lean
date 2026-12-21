import Proofs.KzgVerifyCellKzgProofBatch.X86ShiftLookup
import Proofs.KzgVerifyCellKzgProofBatch.PowerBounds
import Proofs.KzgVerifyBlobKzgProofBatch.X86WeightArgs

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 5200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Shift
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord leaWord load_word_effect lea_word_effect)
open Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Calculate (add_step shift)
open private scale_step from Proofs.KzgVerifyBlobKzgProofBatch.X86CalcArgs
open Crypto.Kzg.CellChallenge.X86_64 (eventsFor observes)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)

def args (s : Cpu) := execute (code .args) s
def dest (s : Cpu) := s.mem.readSize .q (s.regs.get .rsp + 56#64) + (s.regs.get .rcx <<< 5)
def source (s : Cpu) := s.regs.get .r15 + (s.regs.get .rsi <<< 11)


theorem args_effect (s : Cpu) (live : s.ms = none) :
    let t := args s
    Arrays.Keep s t ∧ t.mem = s.mem ∧
    t.rip = s.rip + 19#64 ∧ t.regs.get .rdi = dest s ∧ t.regs.get .rsi = source s ∧
    t.regs.get .rcx = s.regs.get .rcx := by
  simp only [args,execute,code,List.foldl_cons,List.foldl_nil]
  rw [show (⟨.shift .shl .q (.reg .rsi) (.imm8 11),4⟩ : Instr) = shift .rsi 11 from rfl,
    scale_step _ .rsi _ live (by decide),add_step _ .rsi _ _ (by exact live) rfl,
    step_mov_reg_reg _ _ _ (by exact live),
    show (⟨.shift .shl .q (.reg .rdi) (.imm8 5),4⟩ : Instr) = shift .rdi 5 from rfl,
    scale_step _ .rdi _ (by exact live) (by decide),add_step _ _ _ _ (by exact live) rfl]
  simp (config := {decide := true}) [dest,source,Arrays.Keep,Regs.get_set_ne,Cpu.readOperand,
    Cpu.getReg,Cpu.readMem,Value.trunc_q,Flags.shiftCount,live,Value.writeView_q,
    Ea.addr,Ea.offset,fromReg,BitVec.add_comm]
  bv_omega

theorem args_trace (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp) :
    Native.eventsFor (code .args) s = Native.eventsFor (code .args) t := by
  change eventsFor (code .args) s = eventsFor (code .args) t
  simp only [code,eventsFor]
  simp (disch := first | exact ls | exact lt | decide | rfl) only [
    step_shift_reg_nonzero,step_mov_reg_reg,add_step]
  simp (config := {decide := true}) [observes,localAccesses,dataAccesses,
    operandAccess,Ea.addr,Ea.offset,fromReg,Regs.get_set_ne,Size.bytes,pc,sp]

#print axioms args_effect
#print axioms args_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Shift
