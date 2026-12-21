import Proofs.KzgVerifyCellKzgProofBatch.X86PowerBegin
import Proofs.KzgVerifyCellKzgProofBatch.PowerBounds
import Proofs.KzgVerifyBlobKzgProofBatch.X86WeightArgs

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 5200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Powers
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord leaWord load_word_effect lea_word_effect)
open Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Calculate (add_step shift)
open private scale_step from Proofs.KzgVerifyBlobKzgProofBatch.X86CalcArgs
open Crypto.Kzg.CellChallenge.X86_64 (eventsFor observes)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)

def args (s : Cpu) := execute (code .args) s
def output (s : Cpu) := s.mem.readSize .q (s.regs.get .rsp + 40#64) + (s.regs.get .rax <<< 5)

theorem args_effect (s : Cpu) (live : s.ms = none) :
    let t := args s
    Arrays.Keep s t ∧ t.mem = s.mem ∧ t.rip = s.rip + 23#64 ∧
    t.regs.get .rdi = output s - 32#64 ∧ t.regs.get .rsi = s.regs.get .r15 + 262144#64 ∧
    t.regs.get .rdx = output s := by
  simp only [args,execute,code,List.foldl_cons,List.foldl_nil]
  rw [show (⟨.shift .shl .q (.reg .rax) (.imm8 5),4⟩ : Instr) = shift .rax 5 from rfl,
    scale_step _ .rax _ live (by decide)]
  simp (disch := first | exact live | decide | rfl) only [load_word_effect,lea_word_effect,add_step]
  simp (config := {decide := true}) [output,Arrays.Keep,Regs.get_set_ne,Cpu.readOperand,
    Cpu.getReg,Value.trunc_q,Flags.shiftCount,BitVec.add_assoc,live,BitVec.sub_eq_add_neg]

theorem args_trace (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp) :
    Native.eventsFor (code .args) s = Native.eventsFor (code .args) t := by
  change eventsFor (code .args) s = eventsFor (code .args) t
  simp only [code,eventsFor]
  simp (disch := first | exact ls | exact lt | decide | rfl) only [
    step_shift_reg_nonzero,load_word_effect,lea_word_effect,add_step]
  simp (config := {decide := true}) [observes,localAccesses,dataAccesses,loadWord,leaWord,
    operandAccess,Ea.addr,Ea.offset,fromReg,Regs.get_set_ne,Size.bytes,pc,sp]

#print axioms args_effect
#print axioms args_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Powers
