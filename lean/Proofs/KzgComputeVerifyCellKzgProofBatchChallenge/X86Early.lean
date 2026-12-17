import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Opened
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

open Crypto.X86_64 (savedReg)

variable {s u : Cpu} {b : Buffers} {q : Request} {fixed : Crypto.Baseline.Region → Prop}

structure EarlyResult (s v : Cpu) (b : Buffers) (q : Request) : Prop where
  referenceResult : reference b.scratch.bytes q = (v.regs.get .rax,none)
  outside : ∀ r, (stack s).Disjoint r → Same (byteView s.mem) (byteView v.mem) r
  back : v.rip = s.mem.readSize .q (s.regs.get .rsp)
  sp : v.regs.get .rsp = s.regs.get .rsp + 8#64
  live : v.ms = none
  preserved : ∀ i : Fin 6, v.regs.get (savedReg i) = s.regs.get (savedReg i)

theorem BeforeWrite.return_error (a : EntryData s b q fixed) (h : BeforeWrite s u)
    (site : ReturnSite) (result : reference b.scratch.bytes q = (site.status (u.regs.get .rax),none)) :
    EarlyResult s (execute site.code u) b q := by
  obtain ⟨back,sp,mem,live,value,regs⟩ := site.returned (h.finish a)
  refine ⟨?_,?_,back,sp,live,regs⟩
  · rw [value]
    exact result
  · rw [mem]
    exact h.outside

theorem Screen.outcome (a : EntryData s b q fixed) (opened : BeforeWrite s (afterGuard s))
    (path : Screen b q s u) :
    (∃ site : ReturnSite, (site = .shortSpace ∨ site = .mismatch) ∧
      u.rip = s.rip + BitVec.ofNat 64 site.offset ∧
      EarlyResult s (execute site.code u) b q) ∨
    (b.Ready q ∧ u.rip = s.rip + 114#64 ∧ LengthInputs u b q ∧ BeforeWrite s u) := by
  cases path with
  | small _ branch result =>
    exact .inl ⟨.shortSpace,.inl rfl,branch,opened.return_error a .shortSpace result⟩
  | mismatch _ _ _ _ keep branch result =>
    exact .inl ⟨.mismatch,.inr rfl,branch,(opened.move keep).return_error a .mismatch result⟩
  | ready ok _ _ keep branch args =>
    exact .inr ⟨ok,branch,args,opened.move keep⟩

#print axioms BeforeWrite.return_error
#print axioms Screen.outcome
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
