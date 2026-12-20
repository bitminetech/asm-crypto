import Proofs.KzgVerifyBlobKzgProofBatch.RISCVHeaderFirst
import Proofs.KzgVerifyBlobKzgProofBatch.TranscriptDomain
import Proofs.KzgCellChallenge.RISCVEndian

set_option autoImplicit false
set_option maxRecDepth 65000
set_option maxHeartbeats 36000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Header
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Addr Instruction Width)
open Crypto.BlsXmd.RISCV64 (ins lift add li mov)
open Crypto.Poly1305.RISCV64 (Op execute)
open Transcript (domain0 domain1 preamble elements)

theorem domain_effect (s : CPU)
    (lo : s.mem.read64 (s.pc+9140#64) = domain0)
    (hi : (s.mem.write64 (s.reg 13+24#64) domain0).read64 (s.pc+9148#64) = domain1) :
    let u := execute domain s
    u.reg 13 = s.reg 13 ∧ u.reg 23 = s.reg 23 ∧ u.reg 14 = s.reg 23 ∧
    u.pc = s.pc+34#64 ∧ u.reg 2 = s.reg 2 ∧
    u.mem = preamble s.mem (s.reg 13) := by
  simp [CPU.reg] at hi
  simp (config := {decide := true}) [domain,execute,mov,add,li,ins,lift,
    Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    Width.load,Width.store,CPU.advance,CPU.write,CPU.put,CPU.reg,BitVec.add_assoc,preamble,elements,lo,hi]

theorem reset_effect (s : CPU) :
    let u := execute reset s
    u.reg 24 = s.reg 13+56#64 ∧ u.reg 17 = 0#64 ∧ u.reg 23 = s.reg 23 ∧
    u.pc = s.pc+8#64 ∧ u.reg 2 = s.reg 2 ∧ u.mem = s.mem.write64 (s.reg 2+40#64) 0#64 := by
  simp (config := {decide := true}) [reset,execute,add,li,ins,lift,
    Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    Width.store,CPU.advance,CPU.write,CPU.put,CPU.reg,BitVec.add_assoc]

open Crypto.Kzg.CellChallenge.RISCV64 (storeOctet store_octet_effect storeBytes stored_reverse)

theorem count_effect (s : CPU) :
    let u := execute count s
    u.reg 13 = s.reg 13 ∧ u.reg 23 = s.reg 23 ∧ u.pc = s.pc+64#64 ∧ u.reg 2 = s.reg 2 ∧
    u.mem = s.mem.write64 (s.reg 13+48#64) (Arm64.rev64 (s.reg 14)) := by
  have step (k : Nat) (le : k ≤ 8) :
      let u := execute ((List.range k).flatMap (storeOctet 14 13 48)) s
      u.reg 13 = s.reg 13 ∧ u.reg 14 = s.reg 14 ∧ u.reg 23 = s.reg 23 ∧
      u.pc = s.pc + BitVec.ofNat 64 (8*k) ∧ u.reg 2 = s.reg 2 ∧
      u.mem = storeBytes s.mem (s.reg 13+48#64) (s.reg 14) k := by
    induction k with
    | zero => exact ⟨rfl,rfl,rfl,by simp [execute],rfl,rfl⟩
    | succ k ih =>
      obtain ⟨a,b,c,d,e,f⟩ := ih (by omega)
      simp at a b c d e f
      simp only [List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        Crypto.Poly1305.RISCV64.execute_append,store_octet_effect _ 14 13 48 k (by omega) (by decide)]
      simp (config := {decide := true}) [Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_advance,
        Crypto.RISCV64.reg_write,a,b,c,d,e,f,storeBytes,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
  obtain ⟨x,_,y,pc,sp,mem⟩ := step 8 (by decide)
  rw [stored_reverse] at mem
  exact ⟨x,y,pc,sp,mem⟩

#print axioms count_effect
#print axioms domain_effect
#print axioms reset_effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Header
