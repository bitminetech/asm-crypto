import Proofs.KzgVerifyCellKzgProofBatch.X86IntegrateProduct
import Proofs.KzgVerifyCellKzgProofBatch.PowerBounds
import Proofs.KzgVerifyBlobKzgProofBatch.X86WeightArgs

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 5200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Integrate
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord leaWord load_word_effect lea_word_effect)
open Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Calculate (add_step shift)
open private scale_step from Proofs.KzgVerifyBlobKzgProofBatch.X86CalcArgs
open Crypto.Kzg.CellChallenge.X86_64 (eventsFor observes)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)

def total (s : Cpu) := execute (code .total) s
def sumArg (s : Cpu) := s.regs.get .r15 + 262240#64 + (s.mem.readSize .q (s.regs.get .rsp + 96#64) <<< 5)
def tempArg (s : Cpu) := s.regs.get .rsp + 160#64

open Crypto.Kzg.CellChallenge.X86_64 (storeQ store_effect)
open Crypto.X86_64 (byteView_write64 byteView_read64)
open VerifyBlobKzgProofBatch.StackSlots (other)

theorem total_effect (s : Cpu) (live : s.ms = none) :
    let t := total s
    Arrays.Keep s t ∧ t.mem = s.mem.writeSize .q (s.regs.get .rsp + 120#64) (sumArg s) ∧
    t.rip = s.rip + 38#64 ∧ t.regs.get .rdi = sumArg s ∧ t.regs.get .rsi = tempArg s ∧
    t.regs.get .rdx = s.regs.get .rsp + 128#64 := by
  simp only [total,execute,code,List.foldl_cons,List.foldl_nil]
  simp (disch := first | exact live | decide | rfl) only [load_word_effect,
    step_shift_reg_nonzero,store_effect,lea_word_effect,step_lea]
  simp (config := {decide := true}) [sumArg,tempArg,Arrays.Keep,Regs.get_set_ne,
    Cpu.getReg,Value.trunc_q,Flags.shiftCount,live,Value.writeView_q,
    Ea.offset,BitVec.add_comm,Scale.toVal,BitVec.add_assoc]
  bv_omega

theorem total_trace (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp) :
    Native.eventsFor (code .total) s = Native.eventsFor (code .total) t := by
  change eventsFor (code .total) s = eventsFor (code .total) t
  simp only [code,eventsFor]
  simp (disch := first | exact ls | exact lt | decide | rfl) only [
    step_shift_reg_nonzero,load_word_effect,lea_word_effect,step_lea,store_effect]
  simp (config := {decide := true}) [observes,localAccesses,dataAccesses,loadWord,storeQ,leaWord,
    operandAccess,Ea.addr,Ea.offset,fromReg,Regs.get_set_ne,Size.bytes,pc,sp]

#print axioms total_effect
#print axioms total_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Integrate
