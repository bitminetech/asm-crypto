import Proofs.KzgVerifyBlobKzgProofBatch.RISCVHeaderStart

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 12000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Header
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute execute_append)
open Transcript (work words Constants init initialized)
open Crypto.Baseline (Region Address)
open Crypto.Kzg.BatchImages.Workspace (Ready)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.AES128CTR.RISCV64 (observations DataGrants)
open Crypto.AES128CTR.RISCV64.Op (core)
open PointArgs (Path)

open Crypto.BlsXmd.RISCV64 (ins lift mov add li)
open Crypto.RISCV64 (Instruction Width)
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.Kzg.CellChallenge.RISCV64 (storeOctet liftInstruction)

theorem Start.trace {s t : CPU} {p : Placement} {base : Address} {r : Region} {n : Nat}
    (h : Start p base s r n) (k : Start p base t r n) (stack : s.reg 2 = t.reg 2) : log s = log t := by
  have pc := h.pc.trans k.pc.symm
  have ptr := h.ptr.trans k.ptr.symm
  simp [buffer,CPU.reg] at ptr stack
  rw [stack] at ptr
  simp (config := {decide := true}) [log,ops,first,domain,count,reset,
    show List.range 8 = [0,1,2,3,4,5,6,7] from rfl,storeOctet,liftInstruction,add,li,ins,lift,mov,
    observations,Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,Width.load,Width.store,CPU.advance,CPU.write,CPU.put,CPU.reg,pc,stack,ptr]

#print axioms Start.trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Header
