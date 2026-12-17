import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMOpened
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

open Crypto.HMACSHA256.ARM64 (savedRegister)

variable {s u : State} {b : Buffers} {q : Request} {fixed : Crypto.Baseline.Region → Prop}

structure EarlyResult (s v : State) (b : Buffers) (q : Request) : Prop where
  referenceResult : reference b.scratch.bytes q = (v.readReg64 .x0,none)
  outside : ∀ r, (stack s).Disjoint r → Same s.mem v.mem r
  back : v.pc = s.readReg64 .lr
  sp : v.sp = s.sp
  status : v.status = s.status
  fixed : FixedCPU s v
  preserved : ∀ i : Fin 12, v.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)

theorem BeforeWrite.return_error (a : EntryData s b q fixed) (h : BeforeWrite s u)
    (site : ReturnSite) (result : reference b.scratch.bytes q = (site.status (u.readReg64 .x0),none)) :
    EarlyResult s (runDecoded site.code u) b q := by
  obtain ⟨back,sp,mem,status,value,keep,regs⟩ := site.returned (h.finish a)
  refine ⟨?_,?_,back,sp,status.trans h.status,h.fixed.trans keep,regs⟩
  · rw [value]
    exact result
  · rw [mem]
    exact h.outside

theorem Screen.outcome (a : EntryData s b q fixed) (opened : BeforeWrite s (afterGuard s))
    (path : Screen b q s u) :
    (∃ site : ReturnSite, (site = .shortSpace ∨ site = .mismatch) ∧
      u.pc = s.pc + BitVec.ofNat 64 site.offset ∧
      EarlyResult s (runDecoded site.code u) b q) ∨
    (b.Ready q ∧ u.pc = s.pc + 128#64 ∧ LengthInputs u b q ∧ BeforeWrite s u) := by
  cases path with
  | small _ branch result =>
    exact .inl ⟨.shortSpace,.inl rfl,branch,opened.return_error a .shortSpace result⟩
  | mismatch _ _ _ _ keep branch result =>
    exact .inl ⟨.mismatch,.inr rfl,branch,(opened.move keep).return_error a .mismatch result⟩
  | ready ok _ _ keep branch args =>
    exact .inr ⟨ok,branch,args,opened.move keep⟩

#print axioms BeforeWrite.return_error
#print axioms Screen.outcome
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
