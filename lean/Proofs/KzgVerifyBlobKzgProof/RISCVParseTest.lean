import Proofs.KzgVerifyBlobKzgProof.RISCVParseBack
import Proofs.KzgVerifyBlobKzgProof.RISCVCalculation

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {v : Input} {l : Layout} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.KzgVerifyBlobKzgProof.Image

variable {b : CPU}


open Wrapper (tested testLog failurePC)


structure ForChallenge (l : Layout) (v : Input) (base : Address) (a s : CPU) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (Wrapper.Follow.argPC .challenge)
  regs : Registers l (stack a) s false
  step : Progress l v a s
  commitment : Commitment l v (memory s)
  poly : PolynomialAt l v (memory s)

theorem AfterParse.dest (h : AfterParse l v base a s) :
    (tested .parse s).pc = base + BitVec.ofNat 64
      (if parseCode v = 0 then Wrapper.Follow.argPC .challenge else failurePC .parse) := by
  have value : s.reg 10 = parseCode v := h.result.code
  simp only [tested,h.pc,value,BitVec.add_assoc]
  split <;> rfl

theorem AfterParse.advance (h : AfterParse l v base a s) (ok : parseCode v = 0) :
    ForChallenge l v base a (tested .parse s) := by
  have dest := h.dest
  rw [if_pos ok] at dest
  exact ⟨dest,⟨h.regs.sp,h.regs.settings,h.regs.blob,h.regs.commitment,h.regs.proof,h.regs.valid,h.regs.work⟩,
    ⟨h.step.room,h.step.trail,h.step.saved,⟨h.step.fixed.gp,h.step.fixed.tp⟩⟩,h.commitment,h.result.encoded (h.result.code.trans ok)⟩

theorem AfterParse.reject (p : Entry l v base a) (h : AfterParse l v base a s) (bad : parseCode v ≠ 0) :
    Bypass l v base a (tested .parse s) := by
  have dest := h.dest
  rw [if_neg bad] at dest
  exact ⟨dest,h.regs.sp,h.step.saved,
    h.result.invalid h.step.trail ⟨p.inputs.valid,h.step.room⟩ h.commitment
      (fun zero => bad (h.result.code.symm.trans zero)),⟨h.step.fixed.gp,h.step.fixed.tp⟩⟩

theorem AfterParse.branch (p : Entry l v base a) (h : AfterParse l v base a s) :
    Replay base s (testLog s) (tested .parse s) :=
  Wrapper.test_linked .parse s (by decide) h.pc (p.image _ h.step.trail.toEffect) (p.code _ h.step.trail.toEffect)

theorem AfterParse.branch_pair (p : Entry l v base a) (q : Entry l v base b)
    (h : AfterParse l v base a s) (g : AfterParse l v base b t) :
    ∃ e, List.length e = 1 ∧
      Replay base s e (tested .parse s) ∧
      Replay base t e (tested .parse t) := by
  have eq : (testLog s) = (testLog t) := by
    rw [testLog,testLog,h.pc,g.pc]
  exact ⟨_,rfl,h.branch p,by rw [eq];exact g.branch q⟩

#print axioms AfterParse.dest
#print axioms AfterParse.advance
#print axioms AfterParse.reject
#print axioms AfterParse.branch
#print axioms AfterParse.branch_pair

end Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Stages
