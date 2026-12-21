import Proofs.KzgVerifyCellKzgProofBatch.X86IntegrateComplete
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

def product (s : Cpu) := execute (code .product) s
def coefficient (s : Cpu) := s.mem.readSize .q (s.regs.get .rsp + 192#64) + (s.mem.readSize .q (s.regs.get .rsp + 96#64) <<< 5)
def powerArg (s : Cpu) := s.mem.readSize .q (s.regs.get .rsp + 40#64) + (s.mem.readSize .q (s.regs.get .rsp + 104#64) <<< 5)

open Crypto.Kzg.CellChallenge.X86_64 (storeQ store_effect)
open Crypto.X86_64 (byteView_write64 byteView_read64)
open VerifyBlobKzgProofBatch.StackSlots (other)

theorem product_effect (s : Cpu) (live : s.ms = none) :
    let t := product s
    Arrays.Keep s t ∧ t.mem = s.mem ∧
    t.rip = s.rip + 39#64 ∧ t.regs.get .rdi = coefficient s ∧ t.regs.get .rsi = powerArg s ∧
    t.regs.get .rdx = s.regs.get .rsp + 160#64 := by
  simp only [product,execute,code,List.foldl_cons,List.foldl_nil]
  simp (disch := first | exact live | decide | rfl) only [load_word_effect,
    step_shift_reg_nonzero,add_step,lea_word_effect]
  simp (config := {decide := true}) [coefficient,powerArg,Arrays.Keep,Regs.get_set_ne,Cpu.readOperand,
    Cpu.getReg,Cpu.readMem,Value.trunc_q,Flags.shiftCount,live,Value.writeView_q,
    Ea.addr,Ea.offset,fromReg,BitVec.add_comm]
  bv_omega

theorem product_trace (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp) :
    Native.eventsFor (code .product) s = Native.eventsFor (code .product) t := by
  change eventsFor (code .product) s = eventsFor (code .product) t
  simp only [code,eventsFor]
  simp (disch := first | exact ls | exact lt | decide | rfl) only [
    step_shift_reg_nonzero,load_word_effect,add_step]
  simp (config := {decide := true}) [observes,localAccesses,dataAccesses,loadWord,leaWord,
    operandAccess,Ea.addr,Ea.offset,fromReg,Regs.get_set_ne,Size.bytes,pc,sp]

#print axioms product_effect
#print axioms product_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Integrate
