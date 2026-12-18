import Proofs.BlsMillerAdd.RISCVPrelude
import Proofs.BlsMiller.RISCVChild

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 6400000

namespace Crypto.BlsMillerAdd.RISCV64

open Crypto.BlsMiller (Stage Layout Machine Operands Schedule StageEffect)
open Crypto.BlsMiller.RISCV64 (Context Path Call events)
open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.AES128CTR.RISCV64 (observations)

structure Ready (start : CPU) (l : Layout) (own : Nat) (s : CPU) (off : Nat) : Prop where
  ctx : Context true start l own s
  pointers : Pointers l s
  pc : s.pc = start.pc + BitVec.ofNat 64 off

structure Site (start : CPU) (l : Layout) (own : Nat) (stage : Stage) (site : Nat)
    (s : CPU) (trace : List (List Access)) (out : CPU) : Prop where
  path : Path true start s trace out
  call : Call true start l own (entered stage site s) stage
  link : (entered stage site s).reg 1 = start.pc + BitVec.ofNat 64 (site + 4)
  record : trace = observations (prelude stage site) s ++ events stage.op (entered stage site s)
  retained : ∀ i : Fin 13, i.val ≠ 0 →
    out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  platform : out.reg 3 = s.reg 3 ∧ out.reg 4 = s.reg 4

def machine (start : CPU) (l : Layout) (own : Nat) : Machine CPU (List Access) :=
  ⟨l,schedule.checked,CPU.mem,Ready start l own,Site start l own⟩

private theorem entered_reg (stage : Stage) (site : Nat) (s : CPU)
    (r : Reg) (stable : r ≠ 1#5) :
    (entered stage site s).reg r = (prepared stage s).reg r := by
  change ((prepared stage s).put 1 ((prepared stage s).pc+4#64)).reg r = _
  have neq : r ≠ (1 : Reg) := stable
  simp only [Crypto.RISCV64.reg_put, if_neg neq]
  split
  · rename_i zero
    rw [zero,Crypto.RISCV64.reg_zero]
  · rfl

theorem single (start : CPU) (l : Layout) (own : Nat) : (machine start l own).single := by
  intro stage off site s ok ready args
  change Ready start l own s off at ready
  change Operands l stage s.mem at args
  change schedule.checked.grant off stage site = true at ok
  obtain ⟨grant,h₁,h₂⟩ := Schedule.checked_grant ok
  obtain ⟨ports,prep,addr,target,link,mem⟩ := prepare_call start.pc s stage off site
    ready.ctx.bounds.kind ready.ctx.bounds.space.valid grant ready.pointers ready.pc args
  obtain ⟨head,aligned⟩ := prelude_path ready.ctx.placed ready.pc grant addr
  have pre := ready.ctx.advance head
  have allowed : stage.op = .add → true = false := by
    simp only [schedule,Bool.and_eq_true] at grant
    exact fun h => False.elim (Stage.no_add grant.1.1.1 h)
  have entry : Call true start l own (entered stage site s) stage := by
    refine ⟨pre,ports,?_,h₁,h₂,allowed,target,?_,aligned,?_,?_,?_⟩
    · rw [mem]
      exact args
    · exact (entered_reg stage site s _ (by decide)).trans prep.pointers.sp
    · exact (entered_reg stage site s _ (by decide)).trans prep.left
    · rw [entered_reg _ _ _ _ (by decide)]
      have eq : BlsMillerDouble.RISCV64.second l stage = second l stage := by
        unfold BlsMillerDouble.RISCV64.second second
        cases stage.op <;> rfl
      rw [eq]
      exact prep.secondArg
    · rw [entered_reg _ _ _ _ (by split <;> decide)]
      have eq : BlsMillerDouble.RISCV64.unary stage.op = unary stage.op := by cases stage.op <;> rfl
      rw [eq]
      exact prep.output
  obtain ⟨out,tail,effect,back,sp,regs,gp,tp⟩ := entry.run
  have path := head.append tail
  have keep (i : Fin 13) (h : i.val ≠ 0) :
      out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register := by
    have stable : ∀ j : Fin 13, j.val ≠ 0 →
        (frameSlot j.val).register ∉ [1#5,10#5,11#5,12#5] := by decide +kernel
    exact (regs i).trans (prelude_preserves stage site s _ (stable i h))
  have ptr : Pointers l out := ⟨(keep 3 (by decide)).trans ready.pointers.point,
    (keep 4 (by decide)).trans ready.pointers.affine,
    (keep 5 (by decide)).trans ready.pointers.scalar,
    (keep 2 (by decide)).trans ready.pointers.line,
    (keep 6 (by decide)).trans ready.pointers.work,sp⟩
  rw [mem] at effect
  have step : Site start l own stage site s _ out :=
    ⟨path,entry,link,rfl,keep,gp.trans (prelude_preserves stage site s _ (by decide)),
      tp.trans (prelude_preserves stage site s _ (by decide))⟩
  exact ⟨out,_,step,effect,ready.ctx.advance path,ptr,back.trans link⟩

#print axioms single

end Crypto.BlsMillerAdd.RISCV64
