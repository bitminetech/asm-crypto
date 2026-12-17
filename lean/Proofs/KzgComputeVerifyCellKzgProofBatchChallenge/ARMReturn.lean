import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMExit
import Proofs.KzgComputeChallenge.ARMFinish

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 26000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Kzg.ComputeChallenge.ARM64 (FinishReady)
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)
open Crypto.HMACSHA256.ARM64 (restoreCode restoreState return_code savedRegister)

open Arm64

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
  | .success => 432
  | .forward => 436
  | .shortSpace => 464
  | .mismatch => 496
  | .badCommit => 528
  | .badIndex => 560
  | .badProof => 592

def status (prior : BitVec 64) : ReturnSite → BitVec 64
  | .success => 0
  | .forward => prior
  | .shortSpace => 1
  | .mismatch => 15
  | .badCommit => 13
  | .badIndex => 17
  | .badProof => 14

def code : ReturnSite → List Instr
  | .success => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.success ++ finish
  | .forward => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.finish
  | .shortSpace => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.shortSpace
  | .mismatch => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.mismatch
  | .badCommit => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.badCommit
  | .badIndex => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.badIndex
  | .badProof => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.badProof

def put : ReturnSite → List Instr
  | .success => [.moveWide .W64 .MOVZ .x0 0#16 0]
  | .forward => []
  | .shortSpace => [.moveWide .W64 .MOVZ .x0 1#16 0]
  | .mismatch => [.moveWide .W64 .MOVZ .x0 15#16 0]
  | .badCommit => [.moveWide .W64 .MOVZ .x0 13#16 0]
  | .badIndex => [.moveWide .W64 .MOVZ .x0 17#16 0]
  | .badProof => [.moveWide .W64 .MOVZ .x0 14#16 0]

theorem split_code (site : ReturnSite) : site.code = site.put ++ finish := by
  cases site <;> simp only [code,success_bytes,finish_bytes,shortSpace_bytes,mismatch_bytes,
    badCommit_bytes,badIndex_bytes,badProof_bytes] <;> rfl

theorem size (site : ReturnSite) : site.code.length ≤ 8 := by
  rw [site.split_code,finish_bytes]
  cases site <;> decide +kernel

def prepared (site : ReturnSite) (u : State) := runDecoded site.put u

theorem prepare {s u : State} (site : ReturnSite) (h : FinishReady s u) :
    FinishReady s (site.prepared u) ∧ (site.prepared u).mem = u.mem ∧
    (site.prepared u).readReg64 .x0 = status (u.readReg64 .x0) site ∧
    (site.prepared u).status = u.status ∧ FixedCPU u (site.prepared u) := by
  cases site <;>
    exact ⟨⟨h.stack,h.aligned,h.readable,h.saved⟩,rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl⟩⟩

theorem returned {s u : State} (site : ReturnSite) (h : FinishReady s u) :
    let v := runDecoded site.code u
    v.pc = s.readReg64 .lr ∧ v.sp = s.sp ∧ v.mem = u.mem ∧
    v.status = u.status ∧ v.readReg64 .x0 = status (u.readReg64 .x0) site ∧ FixedCPU u v ∧
    ∀ i : Fin 12, v.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val) := by
  rw [site.split_code,Crypto.Poly1305.ARM64.run_append]
  obtain ⟨ready,mem,value,live,anchor⟩ := site.prepare h
  obtain ⟨pc,sp,unchanged,running,result,held,saved⟩ := finish_effect ready
  exact ⟨pc,sp,unchanged.trans mem,running.trans live,result.trans value,anchor.trans held,saved⟩

#print axioms returned
end ReturnSite
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
