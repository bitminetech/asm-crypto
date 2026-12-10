import Proofs.BlsG1Add.RISCVStandardFront
import Proofs.BlsG1Double.RISCVStandardTrace
import Proofs.BlsFpMul.RISCVTrace
import Proofs.ModularAdd.RISCVAccess

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 7000000

namespace Crypto.BlsG1Add.Standard.RISCV64

open Crypto.BlsG1Add
open Crypto.BlsG1Add.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.BlsG1Double (Operation)
open Crypto.AES128CTR.RISCV64 (observations observations_append run_core linear_run_pc)
open Crypto.P256.ModAdd.RISCV64 (sized_phase_public sizedPhaseChecked publicPath)
open Crypto.Poly1305.RISCV64 (Op execute savedOffset scalar)
open Crypto.HMACSHA256.RISCV64 (frameSlots)

structure SamePublic (s t : CPU) : Prop where
  pc : s.pc = t.pc
  sp : s.reg 2#5 = t.reg 2#5
  first : s.reg 10#5 = t.reg 10#5
  second : s.reg 11#5 = t.reg 11#5
  result : s.reg 12#5 = t.reg 12#5
  link : s.reg 1#5 = t.reg 1#5

theorem SamePublic.layout {s t : CPU} (same : SamePublic s t) : layout s = layout t := by
  unfold Crypto.BlsG1Add.Standard.RISCV64.layout
  rw [show s.reg 10 = t.reg 10 from same.first, show s.reg 11 = t.reg 11 from same.second,
    show s.reg 12 = t.reg 12 from same.result, show s.reg 2 = t.reg 2 from same.sp]

private theorem core_observations (ops : List Op) (s : CPU) :
    observations (aesOps ops) s = Crypto.Poly1305.RISCV64.observations ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih => exact congrArg (_ :: ·) (ih (op.step s))

private theorem empty_regs (s t : CPU) : ∀ r ∈ ([] : List Reg), s.reg r = t.reg r := by simp

private theorem single_reg {s t : CPU} {r : Reg} (agree : s.reg r = t.reg r) :
    ∀ q ∈ [r], s.reg q = t.reg q := by
  intro q h
  obtain rfl := List.mem_singleton.mp h
  exact agree

private theorem linear_end (ops : List Op) {s t : CPU} (linear : (aesOps ops).all Crypto.AES128CTR.RISCV64.Op.linear = true)
    (pc : s.pc = t.pc) : (execute ops s).pc = (execute ops t).pc := by
  rw [← run_core ops s,← run_core ops t]
  change (Crypto.AES128CTR.RISCV64.runDecoded (aesOps ops) s).pc =
    (Crypto.AES128CTR.RISCV64.runDecoded (aesOps ops) t).pc
  rw [linear_run_pc _ _ linear,linear_run_pc _ _ linear,pc]

private theorem capture_public {s t : CPU} (same : SamePublic s t) :
    observations (aesOps capture) s = observations (aesOps capture) t := by
  let allocate : List Op := [scalar (.addi 2 2 (-832#64)) 4]
  let rest := capture.drop 1
  have split : aesOps capture = aesOps allocate ++ aesOps rest := rfl
  have head : observations (aesOps allocate) s = observations (aesOps allocate) t := by
    exact sized_phase_public (extent := 0) (read := []) (write := []) (by decide +kernel)
      (by decide +kernel) same.pc (empty_regs _ _)
  have afterPC := linear_end allocate (by decide +kernel) same.pc
  have allocated_sp (q : CPU) : (execute allocate q).reg 2#5 = q.reg 2#5 + (-832#64) := by
    change ((q.advance 4).put 2#5 (q.reg 2+(-832#64))).reg 2#5 = _
    rw [Crypto.RISCV64.reg_put,if_neg (by decide : (2#5 : Reg) ≠ 0),if_pos rfl]
    rfl
  have sp : (execute allocate s).reg 2#5 = (execute allocate t).reg 2#5 := by
    rw [allocated_sp,allocated_sp,same.sp]
  have tail : observations (aesOps rest) (execute allocate s) = observations (aesOps rest) (execute allocate t) := by
    exact sized_phase_public (extent := 832) (read := []) (write := [2#5]) (by decide +kernel)
      (by decide +kernel) afterPC (single_reg sp)
  rw [split,observations_append,observations_append]
  exact congrArg₂ List.append head (by
    rw [show aesOps allocate = allocate.map .core from rfl,run_core,run_core]
    exact tail)

private theorem leaf_public (op : Operation) {s t : CPU} (pc : s.pc = t.pc)
    (sp : s.reg 2#5 = t.reg 2#5) (out : s.reg 10#5 = t.reg 10#5)
    (left : s.reg 11#5 = t.reg 11#5) (right : s.reg 12#5 = t.reg 12#5)
    (link : s.reg 1#5 = t.reg 1#5) :
    observations (leafCode op) s = observations (leafCode op) t := by
  cases op with
  | add => exact Crypto.BlsFpAdd.RISCV64.Standard.entry_public ⟨pc,out,left,right,link,sp⟩
  | sub => exact Crypto.BlsFpSub.RISCV64.Standard.entry_public ⟨pc,out,left,right,link,sp⟩
  | mul =>
    change observations (aesOps Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode) s =
      observations (aesOps Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode) t
    rw [core_observations,core_observations]
    apply Crypto.BlsFpMul.RISCV64.StandardCall.public_trace
    refine ⟨pc,?_⟩
    intro r here
    simp only [Crypto.BlsFpMul.RISCV64.StandardCall.initialRegisters, List.mem_cons, List.not_mem_nil, or_false] at here
    rcases here with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [Crypto.RISCV64.reg_zero, Crypto.RISCV64.reg_zero]
    · exact link
    · exact sp
    · exact out
    · exact left
    · exact right

private theorem transfer_public (stage : Stage) (site : Nat) {s t : CPU} (pc : s.pc = t.pc) :
    observations (transfer stage site) s = observations (transfer stage site) t := by
  let ops := arguments stage ++ [call stage site]
  change observations (aesOps ops) s = observations (aesOps ops) t
  have code : sizedPhaseChecked 0 [] [] (aesOps ops) = true := by
    rcases stage with ⟨op,i,a,b⟩
    cases a <;> cases b <;>
      simp only [aesOps, ops, arguments, address, inputAddress, List.cons_append, List.nil_append] <;>
      split <;> split <;> split <;> rfl
  have straight : publicPath (aesOps ops) = true := by
    rcases stage with ⟨op,i,a,b⟩
    cases a <;> cases b <;>
      simp only [aesOps, ops, arguments, address, inputAddress, List.cons_append, List.nil_append] <;>
      split <;> split <;> split <;> rfl
  exact sized_phase_public code straight pc (empty_regs _ _)

private theorem site_public {initial final s t : CPU} (same : SamePublic initial final)
    (stage : Stage) (site : Nat)
    (beforeA : AtWrapper initial s (site-argumentBytes stage))
    (beforeB : AtWrapper final t (site-argumentBytes stage)) :
    siteEvents stage site s = siteEvents stage site t := by
  let e := entered stage site s
  let f := entered stage site t
  have sPc : s.pc = t.pc := by rw [beforeA.pc,beforeB.pc,same.pc]
  have work : s.reg 2#5 = t.reg 2#5 := by
    exact beforeA.stack.trans ((congrArg Layout.work same.layout).trans beforeB.stack.symm)
  have first : s.reg 9#5 = t.reg 9#5 :=
    beforeA.first.trans ((congrArg Layout.first same.layout).trans beforeB.first.symm)
  have second : s.reg 18#5 = t.reg 18#5 :=
    beforeA.second.trans ((congrArg Layout.second same.layout).trans beforeB.second.symm)
  have arg (p : Operand) : operandAddress s p = operandAddress t p := by
    cases p
    · simp only [operandAddress,show s.reg 9 = t.reg 9 from first]
    · simp only [operandAddress,show s.reg 18 = t.reg 18 from second]
    · simp only [operandAddress,show s.reg 2 = t.reg 2 from work]
  have left := argument_effect stage s
  have right := argument_effect stage t
  have sameArgs : (prepared stage s).pc = (prepared stage t).pc := by rw [left.pc,right.pc,sPc]
  have sameReg (r : Reg) (unchanged : r ≠ (1 : Reg)) (a : CPU) :
      (entered stage site a).reg r = (prepared stage a).reg r := by
    change ((prepared stage a).put 1 ((prepared stage a).pc+4#64)).reg r = _
    rw [Crypto.RISCV64.reg_put,if_neg unchanged]
    split
    · rename_i h
      rw [h,Crypto.RISCV64.reg_zero]
    · rfl
  have calleePC : e.pc = f.pc := by
    change (prepared stage s).pc + _ = (prepared stage t).pc + _
    rw [sameArgs]
  have linkEq (a : CPU) : (entered stage site a).reg 1#5 = (prepared stage a).pc+4#64 := by
    change ((prepared stage a).put 1 ((prepared stage a).pc+4#64)).reg 1#5 = _
    rw [Crypto.RISCV64.reg_put,if_neg (by decide : (1#5 : Reg) ≠ 0),if_pos (by decide)]
  have link : e.reg 1#5 = f.reg 1#5 :=
    (linkEq s).trans ((congrArg (·+4#64) sameArgs).trans (linkEq t).symm)
  have stackMatch : e.reg 2#5 = f.reg 2#5 :=
    (sameReg 2 (by decide) _).trans (left.workspace.trans (work.trans
      (right.workspace.symm.trans (sameReg 2 (by decide) _).symm)))
  have dst : e.reg 12#5 = f.reg 12#5 :=
    (sameReg 12 (by decide) _).trans (left.output.trans ((arg _).trans
      (right.output.symm.trans (sameReg 12 (by decide) _).symm)))
  have l : e.reg 10#5 = f.reg 10#5 :=
    (sameReg 10 (by decide) _).trans (left.left.trans ((arg _).trans
      (right.left.symm.trans (sameReg 10 (by decide) _).symm)))
  have r : e.reg 11#5 = f.reg 11#5 :=
    (sameReg 11 (by decide) _).trans (left.right.trans ((arg _).trans
      (right.right.symm.trans (sameReg 11 (by decide) _).symm)))
  exact congrArg₂ List.append (transfer_public stage site sPc)
    (leaf_public stage.operation calleePC stackMatch l r dst link)

private theorem stages_public {a b s t outA outB : CPU} {plan : List (Stage × Nat)}
    {es fs : List (List Access)} (same : SamePublic a b)
    (one : StagesWalk a plan s es outA) (two : StagesWalk b plan t fs outB) : es = fs := by
  induction one generalizing t fs outB with
  | nil => cases two; rfl
  | cons atA _ _ ih =>
    cases two with
    | cons atB _ rest =>
      exact congrArg₂ List.append (site_public same _ _ atA atB) (ih rest)

private theorem access_free_public {ops : List Op} {s t : CPU}
    (checked : sizedPhaseChecked 0 [] [] (aesOps ops) = true) (straight : publicPath (aesOps ops) = true)
    (pc : s.pc = t.pc) : observations (aesOps ops) s = observations (aesOps ops) t := by
  exact sized_phase_public checked straight pc (empty_regs _ _)

private theorem same_double_trace {a b : Addr} (rebase : a = b)
    (one : BlsG1Double.Standard.RISCV64.Invocation a) (two : BlsG1Double.Standard.RISCV64.Invocation b)
    (same : BlsG1Double.Standard.RISCV64.SamePublic one.cpu two.cpu)
    {s t : CPU} {e f : List (List Access)}
    (left : BlsG1Double.Standard.RISCV64.Transcript one s e) (right : BlsG1Double.Standard.RISCV64.Transcript two t f) :
    e = f := by
  subst b
  exact BlsG1Double.Standard.RISCV64.transcript_public one two same left right

theorem front_public {base : Addr} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    {endA endB : CPU} {e f : List (List Access)}
    (left : FrontTranscript a endA e) (right : FrontTranscript b endB f) : e = f := by
  obtain ⟨wA,dA,sA,esA,dsA,childA,smallA,workA,startA,enteredA,atA,childEqA,traceA,doneA,_,rfl⟩ := left.stages
  obtain ⟨wB,dB,sB,esB,dsB,childB,smallB,workB,startB,enteredB,atB,childEqB,traceB,doneB,_,rfl⟩ := right.stages
  have useChild : BlsG1Double.Standard.RISCV64.SamePublic childA.cpu childB.cpu := by
    rw [childEqA,childEqB]
    change BlsG1Double.Standard.RISCV64.SamePublic
      (BlsFp6Mul.RISCV64.view (nestedScope sA) sA) (BlsFp6Mul.RISCV64.view (nestedScope sB) sB)
    constructor
    · change sA.pc = sB.pc
      rw [atA.pc,atB.pc]; simp [Image.addr,same.pc]
    · change sA.reg 2 = sB.reg 2
      rw [atA.stack,atB.stack,same.layout]
    · change sA.reg 10 = sB.reg 10
      rw [atA.src,atB.src,same.layout]
    · change sA.reg 11 = sB.reg 11
      rw [atA.dst,atB.dst,same.layout]
    · change sA.reg 1 = sB.reg 1
      rw [atA.link,atB.link,same.pc]
  have x : wA.pc = wB.pc := by rw [startA.pc,startB.pc,same.pc]
  have y : dA.pc = dB.pc := by rw [doneA.pc,doneB.pc,same.pc]
  have doubleCall := access_free_public (ops := enterDoubleCode) (by decide +kernel) (by decide +kernel) x
  have selectCall := access_free_public (ops := enterSelectCode) (by decide +kernel) (by decide +kernel) y
  have rebase : Image.double.addr a.cpu = Image.double.addr b.cpu := by simp [Image.addr,same.pc]
  have both := same_double_trace rebase childA childB useChild traceA traceB
  have reached : (execute enterSelectCode dA).pc = (execute enterSelectCode dB).pc := by
    rw [select_effect dA,select_effect dB]
    change dA.pc+6#64+BitVec.ofInt 64 (StandardImage.riscvSelectDelta-386) = dB.pc+6#64+BitVec.ofInt 64 (StandardImage.riscvSelectDelta-386)
    rw [y]
  have headerEvents := access_free_public (ops := selectorEntryCode) (by decide +kernel) (by decide +kernel) reached
  rw [capture_public same,stages_public same workA workB,doubleCall,both,selectCall,headerEvents]

end Crypto.BlsG1Add.Standard.RISCV64
