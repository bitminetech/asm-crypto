import Proofs.BlsG2Add.RISCVLocalTrace
import Proofs.BlsG2Double.RISCVTrace
import Proofs.ModularAdd.RISCVAccess

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 7000000

namespace Crypto.BlsG2Add.RISCV64

open Crypto.BlsG2Double (Callee)
open Crypto.BlsFp6Mul.RISCV64 (view)
open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.AES128CTR.RISCV64 (observations)
open Crypto.Poly1305.RISCV64 (PublicFlow)
open Crypto.P256.ModAdd.RISCV64 (sized_phase_public sizedPhaseChecked publicPath)

structure SamePublic (s t : CPU) : Prop where
  pc : s.pc = t.pc
  sp : s.reg 2#5 = t.reg 2#5
  first : s.reg 10#5 = t.reg 10#5
  second : s.reg 11#5 = t.reg 11#5
  output : s.reg 12#5 = t.reg 12#5
  link : s.reg 1#5 = t.reg 1#5

theorem SamePublic.layout {s t : CPU} (same : SamePublic s t) : layout s = layout t := by
  unfold Crypto.BlsG2Add.RISCV64.layout
  rw [show s.reg 2 = t.reg 2 from same.sp,show s.reg 10 = t.reg 10 from same.first,
    show s.reg 11 = t.reg 11 from same.second,show s.reg 12 = t.reg 12 from same.output]

theorem wrapper_public {base : Addr} {a b : Invocation base} {s t : CPU} {off : Nat}
    (same : SamePublic a.cpu b.cpu) (left : AtWrapper a.cpu s off) (right : AtWrapper b.cpu t off) :
    PublicFlow callerPublic s t := by
  refine ⟨by rw [left.pc,right.pc,same.pc],?_⟩
  intro r member
  simp only [callerPublic,List.mem_cons,List.mem_nil_iff,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact (Crypto.RISCV64.reg_zero s).trans (Crypto.RISCV64.reg_zero t).symm
  · exact left.stack.trans ((congrArg Layout.work same.layout).trans right.stack.symm)
  · exact left.first.trans ((congrArg Layout.first same.layout).trans right.first.symm)
  · exact left.second.trans ((congrArg Layout.second same.layout).trans right.second.symm)
  · exact left.output.trans ((congrArg Layout.destination same.layout).trans right.output.symm)

private theorem empty_regs (s t : CPU) : ∀ r ∈ ([] : List Reg), s.reg r = t.reg r := by simp

private theorem capture_public {s t : CPU} (same : SamePublic s t) :
    observations (aesOps capture) s = observations (aesOps capture) t := by
  have h : PublicFlow [2,10,11,12,1] s t := ⟨same.pc,by
    intro r present
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at present
    rcases present with rfl | rfl | rfl | rfl | rfl
    · exact same.sp
    · exact same.first
    · exact same.second
    · exact same.output
    · exact same.link⟩
  exact (execute_public (after := []) (by decide +kernel) h).1

private theorem transfer_public (stage : Stage) (site : Nat) {s t : CPU} (pc : s.pc = t.pc) :
    observations (transfer stage site) s = observations (transfer stage site) t := by
  let ops := arguments stage ++ [call stage site]
  change observations (aesOps ops) s = observations (aesOps ops) t
  have code : sizedPhaseChecked 0 [] [] (aesOps ops) = true := by
    rcases stage with ⟨op,i,a,b⟩
    cases a <;> cases b <;>
      simp only [aesOps, ops, arguments, address, List.cons_append, List.nil_append] <;>
      repeat' first | rfl | split
  have straight : publicPath (aesOps ops) = true := by
    rcases stage with ⟨op,i,a,b⟩
    cases a <;> cases b <;>
      simp only [aesOps, ops, arguments, address, List.cons_append, List.nil_append] <;>
      repeat' first | rfl | split
  exact sized_phase_public code straight pc (empty_regs _ _)

private theorem add_public {a b : Addr} (one : BlsFp2AddStandard.RISCV64.Resources a)
    (two : BlsFp2AddStandard.RISCV64.Resources b) (same : BlsFp2AddStandard.RISCV64.SamePublic one.cpu two.cpu) :
    BlsFp2AddStandard.RISCV64.trace one.cpu = BlsFp2AddStandard.RISCV64.trace two.cpu := by
  have eq := one.pc.symm.trans (same.pc.trans two.pc)
  cases eq
  exact BlsFp2AddStandard.RISCV64.public_trace one two same

private theorem sub_public {a b : Addr} (one : BlsFp2SubStandard.RISCV64.Resources a)
    (two : BlsFp2SubStandard.RISCV64.Resources b) (same : BlsFp2SubStandard.RISCV64.SamePublic one.cpu two.cpu) :
    BlsFp2SubStandard.RISCV64.trace one.cpu = BlsFp2SubStandard.RISCV64.trace two.cpu := by
  have eq := one.pc.symm.trans (same.pc.trans two.pc)
  cases eq
  exact BlsFp2SubStandard.RISCV64.public_trace one two same

private theorem square_public {a b : Addr} (one : BlsFp2SquareStandard.RISCV64.Invocation a)
    (two : BlsFp2SquareStandard.RISCV64.Invocation b) (same : BlsFp2SquareStandard.RISCV64.SamePublic one.cpu two.cpu) :
    BlsFp2SquareStandard.RISCV64.trace one.cpu = BlsFp2SquareStandard.RISCV64.trace two.cpu := by
  have eq := one.pc.symm.trans (same.pc.trans two.pc)
  cases eq
  exact BlsFp2SquareStandard.RISCV64.public_trace one two same

private theorem multiply_public {a b : Addr} (one : BlsFp2MulStandard.RISCV64.Invocation a)
    (two : BlsFp2MulStandard.RISCV64.Invocation b) (same : BlsFp2MulStandard.RISCV64.SamePublic one.cpu two.cpu) :
    BlsFp2MulStandard.RISCV64.trace one.cpu = BlsFp2MulStandard.RISCV64.trace two.cpu := by
  have eq := one.pc.symm.trans (same.pc.trans two.pc)
  cases eq
  exact BlsFp2MulStandard.RISCV64.public_trace one two same

private theorem site_public {base : Addr} {a b : Invocation base} {s t : CPU} (same : SamePublic a.cpu b.cpu)
    (stage : Stage) (site : Nat) {es fs : List (List Access)}
    (beforeA : AtWrapper a.cpu s (site-argumentBytes stage))
    (beforeB : AtWrapper b.cpu t (site-argumentBytes stage))
    (sa : StageWalk a stage site s es) (sb : StageWalk b stage site t fs) : es = fs := by
  let e := entered stage site s
  let f := entered stage site t
  have sPc : s.pc = t.pc := by rw [beforeA.pc,beforeB.pc,same.pc]
  have pc : e.pc = f.pc := by rw [sa.located.pc, sb.located.pc]; simp only [BlsG2Double.RISCV64.anchor, doubleAnchor, same.pc]
  have link : e.reg 1 = f.reg 1 := by rw [sa.link, sb.link, same.pc]
  have sp : e.reg 2 = f.reg 2 :=
    sa.located.stack.trans ((congrArg Layout.work same.layout).trans sb.located.stack.symm)
  have dst : e.reg (if Stage.callee stage = .square then 11#5 else 12#5) =
      f.reg (if Stage.callee stage = .square then 11#5 else 12#5) :=
    sa.located.output.trans ((congrArg (fun l => (workSlot l stage.output).base) same.layout).trans sb.located.output.symm)
  have lhs : e.reg 10 = f.reg 10 :=
    sa.located.first.trans ((congrArg (fun l => (operandRegion l stage.left).base) same.layout).trans sb.located.first.symm)
  have rhs (h : Stage.callee stage ≠ .square) : e.reg 11 = f.reg 11 :=
    (sa.located.second h).trans ((congrArg (fun l => (operandRegion l stage.right).base) same.layout).trans
      (sb.located.second h).symm)
  rw [sa.trace,sb.trace, transfer_public stage site sPc]
  apply congrArg (fun body => observations (transfer stage site) t ++ body)
  obtain ⟨op, i, l, r⟩ := stage
  cases op with
  | add =>
    let ta := Add.invocation a sa.places sa.context i l r sa.located sa.fresh sa.left sa.right
    let tb := Add.invocation b sb.places sb.context i l r sb.located sb.fresh sb.left sb.right
    exact add_public ta tb ⟨pc, sp, link, lhs, rhs (by simp [Stage.callee]), dst⟩
  | sub =>
    let ta := Sub.invocation a sa.places sa.context i l r sa.located sa.fresh sa.left sa.right
    let tb := Sub.invocation b sb.places sb.context i l r sb.located sb.fresh sb.left sb.right
    exact sub_public ta tb ⟨pc, sp, link, lhs, rhs (by simp [Stage.callee]), dst⟩
  | mul =>
    by_cases h : l = r
    · subst r
      let ta := BlsFp2SquareStandard.RISCV64.clipped (Square.resources a sa.places sa.context i l sa.located sa.fresh sa.left)
      let tb := BlsFp2SquareStandard.RISCV64.clipped (Square.resources b sb.places sb.context i l sb.located sb.fresh sb.left)
      have dest : e.reg 11 = f.reg 11 := by
        simpa only [Stage.callee, if_pos rfl] using dst
      simpa only [leafEvents, Stage.callee, if_pos rfl] using square_public ta tb ⟨pc, sp, dest, lhs, link⟩
    · let ta := BlsFp2MulStandard.RISCV64.clipped (Mul.resources a sa.places sa.context i l r h sa.located sa.fresh sa.left sa.right)
      let tb := BlsFp2MulStandard.RISCV64.clipped (Mul.resources b sb.places sb.context i l r h sb.located sb.fresh sb.left sb.right)
      have dest : e.reg 12 = f.reg 12 := by
        simpa only [Stage.callee, if_neg h, if_neg (by decide : Callee.mul ≠ .square)] using dst
      have trace := multiply_public ta tb ⟨pc, sp, dest, lhs, rhs (by simp [Stage.callee, h]), link⟩
      simpa only [leafEvents, Stage.callee, if_neg h] using trace

private theorem stages_public {base : Addr} {a b : Invocation base} {s t outA outB : CPU}
    {plan : List (Stage × Nat)} {es fs : List (List Access)} (same : SamePublic a.cpu b.cpu)
    (one : StagesWalk a plan s es outA) (two : StagesWalk b plan t fs outB) : es = fs := by
  induction one generalizing t fs outB with
  | nil => cases two; rfl
  | cons atA headA _ ih =>
    cases two with
    | cons atB headB rest =>
      exact congrArg₂ List.append (site_public same _ _ atA atB headA headB) (ih rest)

theorem core_public {base : Addr} {a b : Invocation base} (same : SamePublic a.cpu b.cpu)
    {u v : CPU} {x y : List (List Access)} (p : CoreRoute a u x) (q : CoreRoute b v y) : x = y := by
  obtain ⟨m,e,f,stagesA,beforeA,finishA,rfl⟩ := p.path
  obtain ⟨n,g,h,stagesB,beforeB,finishB,rfl⟩ := q.path
  have first := compare_public m n (wrapper_public same beforeA beforeB)
    (left := 192) (right := 288) (d := 20) (by decide +kernel) (by decide +kernel)
  have second := compare_public (xCompare m) (xCompare n) first.2
    (left := 384) (right := 480) (d := 21) (by decide +kernel) (by decide +kernel)
  rw [capture_public same,stages_public same stagesA stagesB,first.1,second.1,stages_public same finishA finishB]

end Crypto.BlsG2Add.RISCV64
