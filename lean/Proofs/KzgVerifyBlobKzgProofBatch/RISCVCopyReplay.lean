import Proofs.KzgVerifyBlobKzgProofBatch.RISCVTranscriptCopy

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 28000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Copy
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Access Addr)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.AES128CTR.RISCV64 (DataGrants observations Op)
open PointArgs (Path)

def off (proof : Bool) : Nat := if proof then 556 else 490
def ops := (copyBlock.map liftInstruction).map Crypto.AES128CTR.RISCV64.Op.core

theorem linked (proof : Bool) {p : Placement} (placed : p ∈ riscvShaCalls) :
    Placed.checkFragment p (off proof) ops = true := by
  have all : riscvShaCalls.all (fun q =>
      Placed.checkFragment q (off proof) ops) = true := by cases proof <;> decide +kernel
  exact List.all_eq_true.mp all p placed

theorem same (s t : CPU) (pc : s.pc = t.pc) (src : s.reg 14#5 = t.reg 14#5)
    (dst : s.reg 24#5 = t.reg 24#5) :
    observations ops s = observations ops t := by
  simp [CPU.reg] at src dst
  simp (config := {decide := true}) [observations,ops,copyBlock,liftInstruction,
    Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.advance,CPU.put,CPU.reg,pc,src,dst]

theorem grants (s : CPU)
    (rd : (Access.read (s.reg 14#5) .double).permitted s.mem = true)
    (wr : (Access.write (s.reg 24#5) .double).permitted s.mem = true) :
    DataGrants ops s := by
  simp (config := {decide := true}) [DataGrants,ops,copyBlock,liftInstruction,
    Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.advance,CPU.put,CPU.reg]
  exact ⟨rd,wr⟩

#print axioms linked
#print axioms same
#print axioms grants
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Copy
