import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVOpened
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

open Crypto.HMACSHA256.RISCV64 (frameSlot)

variable {s u : CPU} {b : Buffers} {q : Request} {fixed : Crypto.Baseline.Region → Prop}

structure EarlyResult (s v : CPU) (b : Buffers) (q : Request) : Prop where
  referenceResult : reference b.scratch.bytes q = (v.reg 10#5,none)
  outside : ∀ r, (stack s).Disjoint r → Same s.mem v.mem r
  back : v.pc = s.reg 1#5
  sp : v.reg 2#5 = s.reg 2#5
  held : ∀ r ∈ ([3#5,4#5] : List Reg), v.reg r = s.reg r
  preserved : ∀ i : Fin 13, v.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register

theorem BeforeWrite.return_error (a : EntryData s b q fixed) (h : BeforeWrite s u)
    (site : ReturnSite) (result : reference b.scratch.bytes q = (site.status (u.reg 10#5),none)) :
    EarlyResult s (run site.code u) b q := by
  obtain ⟨back,sp,mem,value,regs,held⟩ := site.returned (h.finish a)
  have stable (r : Reg) (ok : r ∈ ([3#5,4#5] : List Reg)) : u.reg r = s.reg r := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ok
    rcases ok with rfl | rfl
    · exact h.gp
    · exact h.tp
  refine ⟨?_,?_,back,sp,fun r hr => (held r hr).trans (stable r hr),regs⟩
  · rw [value]
    exact result
  · rw [mem]
    exact h.outside

theorem Screen.outcome (a : EntryData s b q fixed) (opened : BeforeWrite s (afterGuard s))
    (path : Screen b q s u) :
    (∃ site : ReturnSite, (site = .shortSpace ∨ site = .mismatch) ∧
      u.pc = s.pc + BitVec.ofNat 64 site.offset ∧
      EarlyResult s (run site.code u) b q) ∨
    (b.Ready q ∧ u.pc = s.pc + 98#64 ∧ LengthInputs u b q ∧ BeforeWrite s u) := by
  cases path with
  | small _ branch result =>
    exact .inl ⟨.shortSpace,.inl rfl,branch,opened.return_error a .shortSpace result⟩
  | mismatch _ _ _ _ keep branch result =>
    exact .inl ⟨.mismatch,.inr rfl,branch,(opened.move keep).return_error a .mismatch result⟩
  | ready ok _ _ keep branch args =>
    exact .inr ⟨ok,branch,args,opened.move keep⟩

#print axioms BeforeWrite.return_error
#print axioms Screen.outcome
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
