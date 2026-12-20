import Proofs.KzgVerifyBlobKzgProofBatch.RISCVLoopState
import Proofs.BlsPairingCheck.Write

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 62000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Loops
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Crypto.RISCV64 (CPU Addr Access Instruction)
open Crypto.Poly1305.RISCV64 (execute CodeGrants)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsXmd.RISCV64 (br ins lift li)
open Crypto.AES128CTR.RISCV64 (DataGrants observations)
open PointArgs (Path)


open Crypto.Poly1305.RISCV64 (Op)
open Crypto.BlsXmd.RISCV64 (add)
open Crypto.AES128CTR.RISCV64.Op (core)

structure Counter (l : Loop) (s : CPU) : Prop where
  read : spill l = true → (Access.read (s.reg 2 + 40) .double).permitted s.mem = true
  write : spill l = true → (Access.write (s.reg 2 + 40) .double).permitted s.mem = true

theorem granted (l : Loop) (s : CPU) (data : Counter l s) :
    DataGrants ((test l).map core) s ∧ DataGrants ((back l).map core) s := by
  cases l <;> simp (config := {decide := true}) [DataGrants,test,back,br,add,ins,lift,
    Crypto.AES128CTR.RISCV64.Op.accesses,Crypto.AES128CTR.RISCV64.Op.step,
    Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.advance,CPU.put,CPU.reg]
  all_goals exact ⟨data.read rfl,data.write rfl⟩

#print axioms granted
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Loops
