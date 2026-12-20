import Proofs.KzgVerifyBlobKzgProofBatch.RISCVTransferFrame
import Proofs.KzgVerifyBlobKzgProofBatch.CallerProgress

set_option autoImplicit false
set_option maxRecDepth 65000
set_option maxHeartbeats 36000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Header
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Addr Instruction Width)
open Crypto.BlsXmd.RISCV64 (ins lift add li mov)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.Kzg.CellChallenge.RISCV64 (storeOctet store_octet_effect)

theorem initial_fixed (s : CPU) : Fixed s (initial s) := by
  constructor <;> simp (config := {decide := true}) [initial,first,execute,add,li,ins,lift,
    Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    CPU.advance,CPU.write,CPU.put,CPU.reg]

theorem domain_fixed (s : CPU) : Fixed s (execute domain s) := by
  constructor <;> simp (config := {decide := true}) [domain,mov,execute,add,li,ins,lift,
    Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    CPU.advance,CPU.write,CPU.put,CPU.reg]

theorem reset_fixed (s : CPU) : Fixed s (execute reset s) := by
  constructor <;> simp (config := {decide := true}) [reset,execute,add,li,ins,lift,
    Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    CPU.advance,CPU.write,CPU.put,CPU.reg]

theorem count_fixed (s : CPU) : Fixed s (execute count s) := by
  have step (k : Nat) (le : k ≤ 8) :
      Fixed s (execute ((List.range k).flatMap (storeOctet 14 13 48)) s) := by
    induction k with
    | zero => constructor <;> rfl
    | succ k ih =>
      simp only [List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        Crypto.Poly1305.RISCV64.execute_append,store_octet_effect _ 14 13 48 k (by omega) (by decide)]
      apply (ih (by omega)).trans
      constructor <;> simp (config := {decide := true}) [Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_advance,
        Crypto.RISCV64.reg_write]
  exact step 8 le_rfl

theorem Entry.fixed {s : CPU} {r : Crypto.Baseline.Region} {n : Nat}
    (_h : Entry s r n) :
    Fixed s (out s) := by
  exact (((initial_fixed s).trans (domain_fixed _)).trans (count_fixed _)).trans (reset_fixed _)

#print axioms initial_fixed
#print axioms domain_fixed
#print axioms reset_fixed
#print axioms count_fixed
#print axioms Entry.fixed
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Header
