import Proofs.KzgVerifyCellKzgProofBatch.X86ScalePowerArgs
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

def mulArgs (s : Cpu) := execute (code .mul) s
def powerAddr (s : Cpu) := s.mem.readSize .q (s.regs.get .rsp + 40#64) + (Rows.index s <<< 5)
def resultAddr (s : Cpu) := s.mem.readSize .q (s.regs.get .rsp + 64#64) + (Rows.index s <<< 5)

theorem mulArgs_effect (s : Cpu) (live : s.ms = none) :
    let t := mulArgs s
    Arrays.Keep s t ∧ t.mem = s.mem ∧ t.rip = s.rip + 32#64 ∧
    t.regs.get .rdi = powerAddr s ∧
    t.regs.get .rsi = s.regs.get .r15 + 262176#64 ∧
    t.regs.get .rdx = resultAddr s := by
  simp only [mulArgs,execute,code,List.foldl_cons,List.foldl_nil]
  simp (disch := first | exact live | decide | rfl) only [load_word_effect,
    step_shift_reg_nonzero,add_step,lea_word_effect]
  simp (config := {decide := true}) [powerAddr,resultAddr,Arrays.Keep,Regs.get_set_ne,Cpu.readOperand,
    Cpu.getReg,Value.trunc_q,Flags.shiftCount,live,Value.writeView_q,
    BitVec.add_comm]
  simp [Rows.index,Rows.addr,BitVec.add_comm]
  bv_omega

theorem mulArgs_trace (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp) :
    Native.eventsFor (code .mul) s = Native.eventsFor (code .mul) t := by
  change eventsFor (code .mul) s = eventsFor (code .mul) t
  simp only [code,eventsFor]
  simp (disch := first | exact ls | exact lt | decide | rfl) only [
    step_shift_reg_nonzero,load_word_effect,add_step]
  simp (config := {decide := true}) [observes,localAccesses,dataAccesses,loadWord,leaWord,
    operandAccess,Ea.addr,Ea.offset,fromReg,Regs.get_set_ne,Size.bytes,pc,sp]


#print axioms mulArgs_effect
#print axioms mulArgs_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Scale
