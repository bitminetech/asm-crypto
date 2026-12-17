import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVExit
import Proofs.KzgComputeChallenge.RISCVFinish

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 26000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.Kzg.FrInverse.RISCV64 (epilogue run frame_exit restored_frame_matches)
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlots restoredFrame_pc restoredFrame_sp
  restoredFrame_memory restoredFrame_slot returned_other_register aligned_link)

open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.RISCV64 (reg_zero)

inductive ReturnSite
  | success
  | forward
  | shortSpace
  | mismatch
  | badCommit
  | badIndex
  | badProof
  deriving DecidableEq

namespace ReturnSite

def offset : ReturnSite → Nat
  | .success => 390
  | .forward => 392
  | .shortSpace => 422
  | .mismatch => 454
  | .badCommit => 486
  | .badIndex => 518
  | .badProof => 550

def status (prior : BitVec 64) : ReturnSite → BitVec 64
  | .success => 0
  | .forward => prior
  | .shortSpace => 1
  | .mismatch => 15
  | .badCommit => 13
  | .badIndex => 17
  | .badProof => 14

def code : ReturnSite → List Op
  | .success => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.success ++ finish
  | .forward => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.finish
  | .shortSpace => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.shortSpace
  | .mismatch => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.mismatch
  | .badCommit => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.badCommit
  | .badIndex => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.badIndex
  | .badProof => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.badProof

def put : ReturnSite → List Op
  | .success => [scalar (.addi 10 0 0#64) 2]
  | .forward => []
  | .shortSpace => [scalar (.addi 10 0 1#64) 2]
  | .mismatch => [scalar (.addi 10 0 15#64) 2]
  | .badCommit => [scalar (.addi 10 0 13#64) 2]
  | .badIndex => [scalar (.addi 10 0 17#64) 2]
  | .badProof => [scalar (.addi 10 0 14#64) 2]

theorem split_code (site : ReturnSite) : site.code = site.put ++ finish := by
  cases site <;> simp only [code,success_bytes,finish_bytes,shortSpace_bytes,mismatch_bytes,
    badCommit_bytes,badIndex_bytes,badProof_bytes] <;> rfl

theorem size (site : ReturnSite) : site.code.length ≤ 16 := by
  rw [site.split_code,finish_bytes]
  cases site <;> decide +kernel

def prepared (site : ReturnSite) (u : CPU) := run site.put u

theorem prepare {s u : CPU} (site : ReturnSite) (h : FinishReady s u) :
    FinishReady s (site.prepared u) ∧ (site.prepared u).mem = u.mem ∧
    (site.prepared u).reg 10#5 = status (u.reg 10#5) site ∧
    ∀ r ∈ ([3#5,4#5] : List Reg), (site.prepared u).reg r = u.reg r := by
  cases site <;> simp (config := {decide := true}) [prepared,put,status,run,scalar,Op.step,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    show u.reg 0#5 = 0 from reg_zero u,Crypto.RISCV64.reg_put]
  all_goals first
    | exact h
    | (constructor <;> first
        | exact h.link
        | (simp (config := {decide := true}) [Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_advance]
           first | exact h.stack | exact h.saved))

theorem returned {s u : CPU} (site : ReturnSite) (h : FinishReady s u) :
    let v := run site.code u
    v.pc = s.reg 1#5 ∧ v.reg 2#5 = s.reg 2#5 ∧ v.mem = u.mem ∧
    v.reg 10#5 = status (u.reg 10#5) site ∧
    (∀ i : Fin 13, v.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register) ∧
    ∀ r ∈ ([3#5,4#5] : List Reg), v.reg r = u.reg r := by
  rw [site.split_code,Crypto.Kzg.FrInverse.RISCV64.run_append]
  obtain ⟨ready,mem,value,fixed⟩ := site.prepare h
  obtain ⟨pc,sp,unchanged,result,saved,held⟩ := finish_effect ready
  exact ⟨pc,sp,unchanged.trans mem,result.trans value,saved,fun r hr => (held r hr).trans (fixed r hr)⟩

#print axioms returned
end ReturnSite
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
