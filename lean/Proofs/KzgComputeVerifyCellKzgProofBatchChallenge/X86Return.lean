import Proofs.KzgChallenge.X86Setup
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Exit
import Proofs.KzgComputeChallenge.X86Finish

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 26000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (savedReg)
open Crypto.HMACSHA256.X86_64 (returnCode return_run restored_status savedOffset)
open Crypto.Kzg.FrInverse.X86_64 (execute_return)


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
  | .success => 485
  | .forward => 490
  | .shortSpace => 505
  | .mismatch => 525
  | .badCommit => 545
  | .badIndex => 565
  | .badProof => 585

def status (prior : BitVec 64) : ReturnSite → BitVec 64
  | .success => 0
  | .forward => prior
  | .shortSpace => 1
  | .mismatch => 15
  | .badCommit => 13
  | .badIndex => 17
  | .badProof => 14

def code : ReturnSite → List Instr
  | .success => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.success ++ finish
  | .forward => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.finish
  | .shortSpace => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.shortSpace
  | .mismatch => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.mismatch
  | .badCommit => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.badCommit
  | .badIndex => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.badIndex
  | .badProof => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.badProof

def put : ReturnSite → List Instr
  | .success => [⟨.mov .d (.reg .rax) (.imm 0#64), 5⟩]
  | .forward => []
  | .shortSpace => [⟨.mov .d (.reg .rax) (.imm 1#64), 5⟩]
  | .mismatch => [⟨.mov .d (.reg .rax) (.imm 15#64), 5⟩]
  | .badCommit => [⟨.mov .d (.reg .rax) (.imm 13#64), 5⟩]
  | .badIndex => [⟨.mov .d (.reg .rax) (.imm 17#64), 5⟩]
  | .badProof => [⟨.mov .d (.reg .rax) (.imm 14#64), 5⟩]

theorem split_code (site : ReturnSite) : site.code = site.put ++ finish := by
  cases site <;> simp only [code,success_bytes,finish_bytes,shortSpace_bytes,mismatch_bytes,
    badCommit_bytes,badIndex_bytes,badProof_bytes] <;> rfl

theorem size (site : ReturnSite) : site.code.length ≤ 9 := by
  rw [site.split_code,finish_bytes]
  cases site <;> decide +kernel

def prepared (site : ReturnSite) (u : Cpu) := execute site.put u

theorem prepare {s u : Cpu} (site : ReturnSite) (h : FinishReady s u) :
    FinishReady s (site.prepared u) ∧ (site.prepared u).mem = u.mem ∧
    (site.prepared u).regs.get .rax = status (u.regs.get .rax) site := by
  cases site <;> simp only [prepared,put,status,execute,List.foldl_cons,List.foldl_nil]
  all_goals first
    | exact ⟨h,True.intro,True.intro⟩
    | (rw [Crypto.Kzg.Challenge.X86_64.move_imm_d _ _ _ _ h.live]
       exact ⟨⟨h.live,h.stack,h.link,h.target,h.saved⟩,rfl,rfl⟩)

theorem returned {s u : Cpu} (site : ReturnSite) (h : FinishReady s u) :
    let v := execute site.code u
    v.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    v.regs.get .rsp = s.regs.get .rsp + 8#64 ∧ v.mem = u.mem ∧ v.ms = none ∧
    v.regs.get .rax = status (u.regs.get .rax) site ∧
    ∀ i : Fin 6, v.regs.get (savedReg i) = s.regs.get (savedReg i) := by
  rw [site.split_code,Crypto.Poly1305.X86_64.execute_append]
  obtain ⟨ready,mem,value⟩ := site.prepare h
  obtain ⟨pc,sp,unchanged,live,result,saved⟩ := finish_effect ready
  exact ⟨pc,sp,unchanged.trans mem,live,result.trans value,saved⟩

#print axioms returned
end ReturnSite
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
