import Proofs.KzgVerifyCellKzgProofBatch.ScaleExponent
import Proofs.KzgVerifyCellKzgProofBatch.X86ScaleCursor

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Scale
open Blocks (Context Installed)
open Crypto.Baseline (Address)
open X86 Crypto.X86_64
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect)
open Crypto.Kzg.Challenge.X86_64 (store_imm_q)

variable {c : Context} {s t : Cpu} {q : Address} {n : Nat}

def init (s : Cpu) := execute (code .init) s

theorem init_effect (s : Cpu) (live : s.ms = none) :
    Arrays.Keep s (init s) ∧ (init s).rip = s.rip + 53#64 ∧
    Rows.index (init s) = 0 ∧
    byteView (init s).mem = (Scaling.init (byteView s.mem)
      (s.regs.get .r15 + 262208#64)).write64 (s.regs.get .rsp + 104#64) 0 := by
  simp (disch := exact live) only [init,code,execute,List.foldl_cons,List.foldl_nil,fromReg,store_imm_q]
  simp (config := {decide := true}) [Arrays.Keep,Rows.index,Rows.addr,read64_write64,byteView_write64,
    Scaling.init,Crypto.HMACSHA256.ARM64.writeWords,BitVec.add_assoc]

theorem init_trace (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (work : s.regs.get .r15 = t.regs.get .r15) :
    Native.eventsFor (code .init) s = Native.eventsFor (code .init) t := by
  simp (disch := first | exact ls | exact lt) only [code,Native.eventsFor,fromReg,store_imm_q]
  simp (config := {decide := true}) [Native.data,
    Crypto.Kzg.CellChallenge.X86_64.observes,Crypto.HMACSHA256.X86_64.localAccesses,
    dataAccesses,operandAccess,Ea.addr,Ea.offset,pc,sp,work]

#print axioms init_effect
#print axioms init_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Scale
