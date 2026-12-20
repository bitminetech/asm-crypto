import Proofs.KzgVerifyBlobKzgProof.X86ParseBack
import Proofs.KzgVerifyBlobKzgProof.X86Calculation

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {v : Input} {l : Layout} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.KzgVerifyBlobKzgProof.Image

variable {b : Cpu} {fast : Bool} {auth right : Authority}


open Wrapper (tested testLog failurePC)


structure ForChallenge (l : Layout) (v : Input) (base : Address) (a s : Cpu) : Prop where
  pc : s.rip = base + BitVec.ofNat 64 (Wrapper.Follow.argPC .challenge)
  regs : Registers l (stack a) s false
  step : Progress l v a s
  commitment : Commitment l v (memory s)
  poly : PolynomialAt l v (memory s)

theorem AfterParse.dest (h : AfterParse l v base a s) :
    (tested .parse s).rip = base + BitVec.ofNat 64
      (if parseCode v = 0 then Wrapper.Follow.argPC .challenge else failurePC .parse) := by
  rw [Wrapper.low_status s h.result.status,h.pc,h.result.code,BitVec.add_assoc]
  split <;> rfl

theorem AfterParse.advance (h : AfterParse l v base a s) (ok : parseCode v = 0) :
    ForChallenge l v base a (tested .parse s) := by
  have dest := h.dest
  rw [if_pos ok] at dest
  exact ⟨dest,⟨h.regs.sp,h.regs.settings,h.regs.blob,h.regs.commitment,h.regs.proof,h.regs.valid,h.regs.work,h.regs.live⟩,
    ⟨h.step.room,h.step.trail,h.step.saved⟩,h.commitment,h.result.encoded (h.result.code.trans ok)⟩

theorem AfterParse.reject (p : Entry l v base fast auth a) (h : AfterParse l v base a s) (bad : parseCode v ≠ 0) :
    Bypass l v base a (tested .parse s) := by
  have dest := h.dest
  rw [if_neg bad] at dest
  exact ⟨dest,h.regs.sp,h.step.saved,
    h.result.invalid h.step.trail ⟨p.inputs.valid,h.step.room⟩ h.commitment
      (fun zero => bad (h.result.code.symm.trans zero)),h.regs.live⟩

theorem AfterParse.branch (p : Entry l v base fast auth a) (h : AfterParse l v base a s) (targets : Branches base) :
    LinkedReplay (profileWrapperFamily fast base) auth s (testLog .parse s) (tested .parse s) :=
  Wrapper.test_linked .parse (by decide) h.pc h.regs.live (p.image _ h.step.trail.toEffect) p.code
    (targets .parse (by decide))

theorem AfterParse.branch_pair (p : Entry l v base fast auth a) (q : Entry l v base fast right b)
    (h : AfterParse l v base a s) (g : AfterParse l v base b t) (targets : Branches base) :
    ∃ e, List.length e = 2 ∧
      LinkedReplay (profileWrapperFamily fast base) auth s e (tested .parse s) ∧
      LinkedReplay (profileWrapperFamily fast base) right t e (tested .parse t) := by
  have eq : (testLog .parse s) = (testLog .parse t) := by
    rw [testLog,testLog,h.pc,g.pc]
  exact ⟨testLog .parse s,rfl,h.branch p targets,by rw [eq];exact g.branch q targets⟩

#print axioms AfterParse.dest
#print axioms AfterParse.advance
#print axioms AfterParse.reject
#print axioms AfterParse.branch
#print axioms AfterParse.branch_pair

end Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages
