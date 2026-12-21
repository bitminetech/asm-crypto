import Proofs.KzgVerifyCellKzgProofBatch.X86ShiftArgs
import Proofs.BlsG1Neg.X86CopyMemory

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 5800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Shift
open X86
open Crypto.X86_64 (byteView dataAccesses operandAccess)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.Kzg.CellChallenge.X86_64 (storeQ store_effect eventsFor observes)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect)
open Crypto.BlsG1Neg.X86_64 (copiedMemory)

def copied (s : Cpu) := execute (code .copy) s

theorem copy_effect (s : Cpu) (live : s.ms = none) :
    let t := copied s
    Arrays.Keep s t ∧ t.rip = s.rip + 30#64 ∧
    t.regs.get .rcx = s.regs.get .rcx ∧
    t.mem = copiedMemory 4 s.mem (s.regs.get .rsi) (s.regs.get .rdi) := by
  simp only [copied,code,execute,List.foldl_cons,List.foldl_nil]
  simp (disch := exact live) only [load_word_effect,store_effect]
  simp (config := {decide := true}) [Arrays.Keep,copiedMemory,
    Regs.get_set_ne,Regs.get_set_same,BitVec.add_assoc]

theorem copy_trace (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (src : s.regs.get .rsi = t.regs.get .rsi)
    (dst : s.regs.get .rdi = t.regs.get .rdi) :
    Native.eventsFor (code .copy) s = Native.eventsFor (code .copy) t := by
  change eventsFor (code .copy) s = eventsFor (code .copy) t
  simp only [code,eventsFor]
  simp (disch := first | exact ls | exact lt) only [load_word_effect,store_effect]
  simp (config := {decide := true}) [observes,localAccesses,dataAccesses,operandAccess,loadWord,
    storeQ,fromReg,Ea.addr,Ea.offset,Regs.get_set_ne,Size.bytes,pc,src,dst]

#print axioms copy_effect
#print axioms copy_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Shift
