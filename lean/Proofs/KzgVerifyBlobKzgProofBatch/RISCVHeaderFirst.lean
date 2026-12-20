import Proofs.KzgVerifyBlobKzgProofBatch.RISCVHeaderOps
import Proofs.KzgVerifyBlobKzgProofBatch.TranscriptHeader
import Proofs.KzgCellChallenge.RISCVEndian

set_option autoImplicit false
set_option maxRecDepth 65000
set_option maxHeartbeats 36000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Header
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Addr Instruction Width)
open Crypto.BlsXmd.RISCV64 (ins lift add li)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Transcript (words)

def buffer (s : CPU) := s.mem.read64 (s.reg 2 + 24#64)
def initial (s : CPU) := execute first s

theorem metadata (s : CPU) :
    let u := initial s
    u.reg 13 = buffer s ∧ u.reg 23 = s.reg 23 ∧ u.pc = s.pc+32#64 ∧ u.reg 2 = s.reg 2 ∧
    u.mem = writeWords s.mem (buffer s) (words (s.reg 23)) 3 := by
  simp (config := {decide := true}) [initial,first,buffer,words,writeWords,execute,add,li,ins,lift,
    Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    Width.load,Width.store,CPU.advance,CPU.write,CPU.put,CPU.reg,BitVec.add_assoc]
  all_goals rfl

#print axioms metadata
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Header
