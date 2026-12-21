import Proofs.KzgVerifyCellKzgProofBatch.X86ScaleLaunch
import Proofs.KzgVerifyCellKzgProofBatch.PowerBounds
import Proofs.KzgVerifyBlobKzgProofBatch.X86WeightArgs

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 5200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Scale
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord leaWord load_word_effect lea_word_effect)
open Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Calculate (add_step shift)
open private scale_step from Proofs.KzgVerifyBlobKzgProofBatch.X86CalcArgs
open Crypto.Kzg.CellChallenge.X86_64 (eventsFor observes)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)

def args (s : Cpu) := execute (code .power) s
def shiftAddr (s : Cpu) := s.mem.readSize .q (s.regs.get .rsp + 56#64) + (s.regs.get .rax <<< 5)

theorem args_effect (s : Cpu) (live : s.ms = none) :
    let t := args s
    Arrays.Keep s t ∧ t.mem = s.mem ∧ t.rip = s.rip + 26#64 ∧
    t.regs.get .rdi = shiftAddr s ∧
    t.regs.get .rsi = s.regs.get .r15 + 262208#64 ∧
    t.regs.get .rdx = s.regs.get .r15 + 262176#64 := by
  simp only [args,execute,code,List.foldl_cons,List.foldl_nil]
  simp (disch := first | exact live | decide | rfl) only [step_mov_reg_reg,
    step_shift_reg_nonzero,add_step,lea_word_effect]
  simp (config := {decide := true}) [shiftAddr,Arrays.Keep,Regs.get_set_ne,Cpu.readOperand,
    Cpu.getReg,Cpu.readMem,Value.trunc_q,Flags.shiftCount,live,Value.writeView_q,
    Ea.addr,Ea.offset,fromReg,BitVec.add_comm]
  bv_omega

theorem args_trace (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp) :
    Native.eventsFor (code .power) s = Native.eventsFor (code .power) t := by
  change eventsFor (code .power) s = eventsFor (code .power) t
  simp only [code,eventsFor]
  simp (disch := first | exact ls | exact lt | decide | rfl) only [
    step_shift_reg_nonzero,step_mov_reg_reg,add_step,lea_word_effect]
  simp (config := {decide := true}) [observes,localAccesses,dataAccesses,leaWord,
    operandAccess,Ea.addr,Ea.offset,fromReg,Regs.get_set_ne,Size.bytes,pc,sp]


#print axioms args_effect
#print axioms args_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Scale
