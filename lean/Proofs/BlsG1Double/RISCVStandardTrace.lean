import Proofs.BlsG1Double.RISCVStandardSerial
import Proofs.BlsFpMul.RISCVStandardTrace
import Proofs.BlsFpAdd.RISCVStandardEntryPath
import Proofs.BlsFpSub.RISCVStandardEntryPath
import Proofs.ModularAdd.RISCVAccess

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 7000000

namespace Crypto.BlsG1Double.Standard.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.AES128CTR.RISCV64 (observations observations_append run_core linear_run_pc)
open Crypto.P256.ModAdd.RISCV64 (sized_phase_public sizedPhaseChecked publicPath)
open Crypto.Poly1305.RISCV64 (Op execute savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)

structure SamePublic (s t : CPU) : Prop where
  pc : s.pc = t.pc
  sp : s.reg 2#5 = t.reg 2#5
  input : s.reg 10#5 = t.reg 10#5
  result : s.reg 11#5 = t.reg 11#5
  link : s.reg 1#5 = t.reg 1#5

theorem SamePublic.layout {s t : CPU} (same : SamePublic s t) : layout s = layout t := by
  unfold Crypto.BlsG1Double.Standard.RISCV64.layout
  rw [show s.reg 10 = t.reg 10 from same.input, show s.reg 11 = t.reg 11 from same.result,
    show s.reg 2 = t.reg 2 from same.sp]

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
  let allocate : List Op := [scalar (.addi 2 2 (-592#64)) 4]
  let rest := capture.drop 1
  have split : aesOps capture = aesOps allocate ++ aesOps rest := rfl
  have head : observations (aesOps allocate) s = observations (aesOps allocate) t := by
    exact sized_phase_public (extent := 0) (read := []) (write := []) (by decide +kernel)
      (by decide +kernel) same.pc (empty_regs _ _)
  have afterPC := linear_end allocate (by decide +kernel) same.pc
  have allocated_sp (q : CPU) : (execute allocate q).reg 2#5 = q.reg 2#5 + (-592#64) := by
    change ((q.advance 4).put 2#5 (q.reg 2+(-592#64))).reg 2#5 = _
    rw [Crypto.RISCV64.reg_put,if_neg (by decide : (2#5 : Reg) ≠ 0),if_pos rfl]
    rfl
  have sp : (execute allocate s).reg 2#5 = (execute allocate t).reg 2#5 := by
    rw [allocated_sp,allocated_sp,same.sp]
  have tail : observations (aesOps rest) (execute allocate s) = observations (aesOps rest) (execute allocate t) := by
    exact sized_phase_public (extent := 592) (read := []) (write := [2#5]) (by decide +kernel)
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
      simp only [aesOps, ops, arguments, address, List.cons_append, List.nil_append] <;>
      split <;> split <;> split <;> rfl
  have straight : publicPath (aesOps ops) = true := by
    rcases stage with ⟨op,i,a,b⟩
    cases a <;> cases b <;>
      simp only [aesOps, ops, arguments, address, List.cons_append, List.nil_append] <;>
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
  have source : s.reg 18#5 = t.reg 18#5 :=
    beforeA.source.trans ((congrArg Layout.source same.layout).trans beforeB.source.symm)
  have arg (p : Operand) : operandAddress s p = operandAddress t p := by
    cases p
    · simp only [operandAddress,show s.reg 18 = t.reg 18 from source]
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

private theorem test_cycle_public {s t : CPU} (pc : s.pc = t.pc)
    (ptr : s.reg 29#5 = t.reg 29#5) :
    observations (aesOps testCycle) s = observations (aesOps testCycle) t := by
  let first := testCycle.take 1
  let last := testCycle.drop 1
  have front : observations (aesOps first) s = observations (aesOps first) t := by
    exact sized_phase_public (extent := 8) (read := [29#5]) (write := []) (by decide +kernel)
      (by decide +kernel) pc (single_reg ptr)
  have tail := access_free_public (ops := last) (by decide +kernel) (by decide +kernel)
    (linear_end first (by decide +kernel) pc)
  rw [show aesOps testCycle = aesOps first ++ aesOps last from rfl, observations_append, observations_append]
  exact congrArg₂ List.append front (by rw [show aesOps first = first.map .core from rfl,run_core,run_core]; exact tail)

private theorem select_cycle_public {s t : CPU} (pc : s.pc = t.pc) (src : s.reg 29#5 = t.reg 29#5)
    (tmp : s.reg 31#5 = t.reg 31#5) (dst : s.reg 30#5 = t.reg 30#5) :
    observations (aesOps selectCycle) s = observations (aesOps selectCycle) t := by
  have front : observations (aesOps merge) s = observations (aesOps merge) t := by
    apply sized_phase_public (extent := 8) (read := [29#5,31#5]) (write := [30#5])
      (by decide +kernel) (by decide +kernel) pc
    intro r h
    change r ∈ ([29#5,31#5,30#5] : List Reg) at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact src
    · exact tmp
    · exact dst
  have tail := access_free_public (ops := selectAdvance) (by decide +kernel) (by decide +kernel)
    (linear_end merge (by decide +kernel) pc)
  rw [show aesOps selectCycle = aesOps merge ++ aesOps selectAdvance from rfl, observations_append, observations_append]
  exact congrArg₂ List.append front (by rw [show aesOps merge = merge.map .core from rfl,run_core,run_core]; exact tail)

private theorem scan_public {s t : CPU} (pc : s.pc = t.pc) (src : s.reg 18#5 = t.reg 18#5)
    (n : Nat) (fits : n ≤ 6) : loopEvents testCycle (scanStart s) n = loopEvents testCycle (scanStart t) n := by
  have a := scan_setup s
  have b := scan_setup t
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨x,xa⟩ := scan_loop (scanStart s) a.count n (by omega)
    obtain ⟨y,ya⟩ := scan_loop (scanStart t) b.count n (by omega)
    have here : (loop testCycle n (scanStart s)).pc = (loop testCycle n (scanStart t)).pc := by
      rw [xa,ya,a.pc,b.pc,pc]
    have p : (loop testCycle n (scanStart s)).reg 29#5 = (loop testCycle n (scanStart t)).reg 29#5 := by
      rw [x.cursor,y.cursor,a.cursor,b.cursor,src]
    exact congrArg₂ List.append (ih (by omega)) (test_cycle_public here p)

private theorem select_events_same {p q : CPU}
    (pc : p.pc = q.pc) (src : p.reg 29#5 = q.reg 29#5)
    (tmp : p.reg 31#5 = q.reg 31#5) (dst : p.reg 30#5 = q.reg 30#5)
    (countP : p.reg 7#5 = 18#64) (countQ : q.reg 7#5 = 18#64)
    (n : Nat) (fits : n ≤ 18) :
    loopEvents selectCycle p n = loopEvents selectCycle q n := by
  induction n with
  | zero =>
    change ([] : List (List Access)) = []
    rfl
  | succ n ih =>
    obtain ⟨sourceP,tempP,destP,pcP⟩ := select_cursors p countP n (by omega)
    obtain ⟨sourceQ,tempQ,destQ,pcQ⟩ := select_cursors q countQ n (by omega)
    have tail := select_cycle_public (s := loop selectCycle n p) (t := loop selectCycle n q)
      (by rw [pcP,pcQ,pc]) (by rw [sourceP,sourceQ,src])
      (by rw [tempP,tempQ,tmp]) (by rw [destP,destQ,dst])
    exact congrArg₂ List.append (ih (by omega)) tail

private theorem select_loop_public {base : Addr} (a b : Invocation base) {s t : CPU}
    (same : SamePublic a.cpu b.cpu) (pa : AtWrapper a.cpu s 272) (pb : AtWrapper b.cpu t 272)
    (n : Nat) (fits : n ≤ 18) :
    loopEvents selectCycle (selectionStart s) n = loopEvents selectCycle (selectionStart t) n := by
  let p := selectionStart s
  let q := selectionStart t
  let u := scanned s
  let v := scanned t
  have sa := selector_setup u
  have sb := selector_setup v
  have ips (r : Reg) (h : r ∈ ([2#5,9#5,18#5] : List Reg)) (eq : s.reg r = t.reg r) :
      u.reg r = v.reg r := (scan_regs s 6 r h).trans (eq.trans (scan_regs t 6 r h).symm)
  have src : p.reg 29#5 = q.reg 29#5 := sa.source.trans ((ips 18#5 (by decide)
    (pa.source.trans ((congrArg Layout.source same.layout).trans pb.source.symm))).trans sb.source.symm)
  have dst : p.reg 30#5 = q.reg 30#5 := sa.destination.trans ((ips 9#5 (by decide)
    (pa.output.trans ((congrArg Layout.destination same.layout).trans pb.output.symm))).trans sb.destination.symm)
  have tmp : p.reg 31#5 = q.reg 31#5 := sa.output.trans ((congrArg (·+336#64) (ips 2#5 (by decide)
    (pa.stack.trans ((congrArg Layout.work same.layout).trans pb.stack.symm)))).trans sb.output.symm)
  have lpc : u.pc = v.pc := by
    have x := (scan_loop (scanStart s) (scan_setup s).count 6 (by decide)).2
    have y := (scan_loop (scanStart t) (scan_setup t).count 6 (by decide)).2
    change u.pc = _ at x
    change v.pc = _ at y
    rw [x,y,(scan_setup s).pc,(scan_setup t).pc,pa.pc,pb.pc,same.pc]
  have pc : p.pc = q.pc := sa.pc.trans ((congrArg (·+18#64) lpc).trans sb.pc.symm)
  change loopEvents selectCycle p n = loopEvents selectCycle q n
  exact select_events_same pc src tmp dst sa.count sb.count n fits

private theorem return_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    observations (aesOps release) s = observations (aesOps release) t := by
  let reload := release.take 14
  let finish := release.drop 14
  have front : observations (aesOps reload) s = observations (aesOps reload) t := by
    exact sized_phase_public (extent := 592) (read := [2#5]) (write := []) (by decide +kernel)
      (by decide +kernel) pc (single_reg sp)
  have tail := access_free_public (ops := finish) (by decide +kernel) (by decide +kernel)
    (linear_end reload (by decide +kernel) pc)
  rw [show aesOps release = aesOps reload ++ aesOps finish from rfl,observations_append,observations_append]
  exact congrArg₂ List.append front (by rw [show aesOps reload = reload.map .core from rfl,run_core,run_core]; exact tail)

theorem transcript_public {base : Addr} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    {u v : CPU} {es fs : List (List Access)} (left : Transcript a u es) (right : Transcript b v fs) :
    es = fs := by
  obtain ⟨s,l,stepsA,atA,emitA,_,rfl⟩ := left.phases
  obtain ⟨t,r,stepsB,atB,emitB,_,rfl⟩ := right.phases
  have pc : s.pc = t.pc := by rw [atA.pc,atB.pc,same.pc]
  have pointer : s.reg 18#5 = t.reg 18#5 :=
    atA.source.trans ((congrArg Layout.source same.layout).trans atB.source.symm)
  have selectPC : (scanned s).pc = (scanned t).pc := by
    have l := (scan_loop (scanStart s) (scan_setup s).count 6 (by decide)).2
    have r := (scan_loop (scanStart t) (scan_setup t).count 6 (by decide)).2
    change (scanned s).pc = _ at l
    change (scanned t).pc = _ at r
    rw [l,r,(scan_setup s).pc,(scan_setup t).pc,pc]
  rw [capture_public same,stages_public same stepsA stepsB,
    access_free_public (ops := testArgs) (by decide +kernel) (by decide +kernel) pc,
    scan_public pc pointer 6 (by decide),
    access_free_public (ops := selectArgs) (by decide +kernel) (by decide +kernel) selectPC,
    select_loop_public a b same atA atB 18 (by decide),
    return_public (by rw [emitA.pc,emitB.pc,same.pc])
      (emitA.sp.trans ((congrArg Layout.work same.layout).trans emitB.sp.symm))]

end Crypto.BlsG1Double.Standard.RISCV64
