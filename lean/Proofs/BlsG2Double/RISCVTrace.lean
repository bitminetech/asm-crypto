import Proofs.BlsG2Double.RISCVSerial
import Proofs.BlsFp2AddStandard.RISCVTrace
import Proofs.BlsFp2SubStandard.RISCVTrace
import Proofs.ModularAdd.RISCVAccess

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 7000000

namespace Crypto.BlsG2Double.RISCV64

open Crypto.BlsFp6Mul.RISCV64 (view)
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
  unfold Crypto.BlsG2Double.RISCV64.layout
  rw [show s.reg 11 = t.reg 11 from same.result, show s.reg 10 = t.reg 10 from same.input,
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
  let allocate : List Op := [scalar (.addi 2 2 (-512#64)) 2]
  let rest := capture.drop 1
  have split : aesOps capture = aesOps allocate ++ aesOps rest := rfl
  have head : observations (aesOps allocate) s = observations (aesOps allocate) t := by
    exact sized_phase_public (extent := 0) (read := []) (write := []) (by decide +kernel)
      (by decide +kernel) same.pc (empty_regs _ _)
  have afterPC := linear_end allocate (by decide +kernel) same.pc
  have allocated_sp (q : CPU) : (execute allocate q).reg 2#5 = q.reg 2#5 + (-512#64) := by
    change ((q.advance 2).put 2#5 (q.reg 2+(-512#64))).reg 2#5 = _
    rw [Crypto.RISCV64.reg_put,if_neg (by decide : (2#5 : Reg) ≠ 0),if_pos rfl]
    rfl
  have sp : (execute allocate s).reg 2#5 = (execute allocate t).reg 2#5 := by
    rw [allocated_sp,allocated_sp,same.sp]
  have tail : observations (aesOps rest) (execute allocate s) = observations (aesOps rest) (execute allocate t) := by
    exact sized_phase_public (extent := 512) (read := []) (write := [2#5]) (by decide +kernel)
      (by decide +kernel) afterPC (single_reg sp)
  rw [split,observations_append,observations_append]
  exact congrArg₂ List.append head (by
    rw [show aesOps allocate = allocate.map .core from rfl,run_core,run_core]
    exact tail)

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
  have pc : e.pc = f.pc := by rw [sa.located.pc, sb.located.pc]; simp only [anchor, same.pc]
  have link : e.reg 1 = f.reg 1 := by rw [sa.link, sb.link, same.pc]
  have sp : e.reg 2 = f.reg 2 :=
    sa.located.stack.trans ((congrArg Layout.work same.layout).trans sb.located.stack.symm)
  have dst : e.reg (if callee stage = .square then 11#5 else 12#5) =
      f.reg (if callee stage = .square then 11#5 else 12#5) :=
    sa.located.output.trans ((congrArg (fun l => (workSlot l stage.output).base) same.layout).trans sb.located.output.symm)
  have lhs : e.reg 10 = f.reg 10 :=
    sa.located.first.trans ((congrArg (fun l => (operandRegion l stage.left).base) same.layout).trans sb.located.first.symm)
  have rhs (h : callee stage ≠ .square) : e.reg 11 = f.reg 11 :=
    (sa.located.second h).trans ((congrArg (fun l => (operandRegion l stage.right).base) same.layout).trans
      (sb.located.second h).symm)
  rw [sa.trace,sb.trace, transfer_public stage site sPc]
  apply congrArg (fun body => observations (transfer stage site) t ++ body)
  obtain ⟨op, i, l, r⟩ := stage
  cases op with
  | add =>
    let ta := Add.invocation a sa.places sa.context i l r sa.located sa.fresh sa.left sa.right
    let tb := Add.invocation b sb.places sb.context i l r sb.located sb.fresh sb.left sb.right
    exact add_public ta tb ⟨pc, sp, link, lhs, rhs (by simp [callee]), dst⟩
  | sub =>
    let ta := Sub.invocation a sa.places sa.context i l r sa.located sa.fresh sa.left sa.right
    let tb := Sub.invocation b sb.places sb.context i l r sb.located sb.fresh sb.left sb.right
    exact sub_public ta tb ⟨pc, sp, link, lhs, rhs (by simp [callee]), dst⟩
  | mul =>
    by_cases h : l = r
    · subst r
      let ta := BlsFp2SquareStandard.RISCV64.clipped (Square.resources a sa.places sa.context i l sa.located sa.fresh sa.left)
      let tb := BlsFp2SquareStandard.RISCV64.clipped (Square.resources b sb.places sb.context i l sb.located sb.fresh sb.left)
      have dest : e.reg 11 = f.reg 11 := by
        simpa only [callee, if_pos rfl] using dst
      simpa only [leafEvents, callee, if_pos rfl] using square_public ta tb ⟨pc, sp, dest, lhs, link⟩
    · let ta := BlsFp2MulStandard.RISCV64.clipped (Mul.resources a sa.places sa.context i l r h sa.located sa.fresh sa.left sa.right)
      let tb := BlsFp2MulStandard.RISCV64.clipped (Mul.resources b sb.places sb.context i l r h sb.located sb.fresh sb.left sb.right)
      have dest : e.reg 12 = f.reg 12 := by
        simpa only [callee, if_neg h, if_neg (by decide : Callee.mul ≠ .square)] using dst
      have trace := multiply_public ta tb ⟨pc, sp, dest, lhs, rhs (by simp [callee, h]), link⟩
      simpa only [leafEvents, callee, if_neg h] using trace

private theorem stages_public {base : Addr} {a b : Invocation base} {s t outA outB : CPU}
    {plan : List (Stage × Nat)} {es fs : List (List Access)} (same : SamePublic a.cpu b.cpu)
    (one : StagesWalk a plan s es outA) (two : StagesWalk b plan t fs outB) : es = fs := by
  induction one generalizing t fs outB with
  | nil => cases two; rfl
  | cons atA headA _ ih =>
    cases two with
    | cons atB headB rest =>
      exact congrArg₂ List.append (site_public same _ _ atA atB headA headB) (ih rest)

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
  let merge := selectCycle.take 6
  let selectAdvance := selectCycle.drop 6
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
    (n : Nat) (fits : n ≤ 12) : loopEvents testCycle (scanStart s) n = loopEvents testCycle (scanStart t) n := by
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
    (countP : p.reg 7#5 = 36#64) (countQ : q.reg 7#5 = 36#64)
    (n : Nat) (fits : n ≤ 36) :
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
    (same : SamePublic a.cpu b.cpu) (pa : AtWrapper a.cpu s 220) (pb : AtWrapper b.cpu t 220)
    (n : Nat) (fits : n ≤ 36) :
    loopEvents selectCycle (selectionStart s) n = loopEvents selectCycle (selectionStart t) n := by
  let p := selectionStart s
  let q := selectionStart t
  let u := scanned s
  let v := scanned t
  have sa := selector_setup u
  have sb := selector_setup v
  have ips (r : Reg) (h : r ∈ ([2#5,9#5,18#5] : List Reg)) (eq : s.reg r = t.reg r) :
      u.reg r = v.reg r := (scan_regs s 12 r h).trans (eq.trans (scan_regs t 12 r h).symm)
  have src : p.reg 29#5 = q.reg 29#5 := sa.source.trans ((ips 18#5 (by decide)
    (pa.source.trans ((congrArg Layout.source same.layout).trans pb.source.symm))).trans sb.source.symm)
  have dst : p.reg 30#5 = q.reg 30#5 := sa.destination.trans ((ips 9#5 (by decide)
    (pa.output.trans ((congrArg Layout.destination same.layout).trans pb.output.symm))).trans sb.destination.symm)
  have tmp : p.reg 31#5 = q.reg 31#5 := sa.output.trans ((congrArg (·+96#64) (ips 2#5 (by decide)
    (pa.stack.trans ((congrArg Layout.work same.layout).trans pb.stack.symm)))).trans sb.output.symm)
  have lpc : u.pc = v.pc := by
    have x := (scan_loop (scanStart s) (scan_setup s).count 12 (by decide)).2
    have y := (scan_loop (scanStart t) (scan_setup t).count 12 (by decide)).2
    change u.pc = _ at x
    change v.pc = _ at y
    rw [x,y,(scan_setup s).pc,(scan_setup t).pc,pa.pc,pb.pc,same.pc]
  have pc : p.pc = q.pc := sa.pc.trans ((congrArg (·+20#64) lpc).trans sb.pc.symm)
  change loopEvents selectCycle p n = loopEvents selectCycle q n
  exact select_events_same pc src tmp dst sa.count sb.count n fits

private theorem return_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    observations (aesOps release) s = observations (aesOps release) t := by
  let reload := release.take 4
  let finish := release.drop 4
  have front : observations (aesOps reload) s = observations (aesOps reload) t := by
    exact sized_phase_public (extent := 512) (read := [2#5]) (write := []) (by decide +kernel)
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
    have l := (scan_loop (scanStart s) (scan_setup s).count 12 (by decide)).2
    have r := (scan_loop (scanStart t) (scan_setup t).count 12 (by decide)).2
    change (scanned s).pc = _ at l
    change (scanned t).pc = _ at r
    rw [l,r,(scan_setup s).pc,(scan_setup t).pc,pc]
  rw [capture_public same,stages_public same stepsA stepsB,
    access_free_public (ops := testArgs) (by decide +kernel) (by decide +kernel) pc,
    scan_public pc pointer 12 (by decide),
    access_free_public (ops := selectArgs) (by decide +kernel) (by decide +kernel) selectPC,
    select_loop_public a b same atA atB 36 (by decide),
    return_public (by rw [emitA.pc,emitB.pc,same.pc])
      (emitA.sp.trans ((congrArg Layout.work same.layout).trans emitB.sp.symm))]

end Crypto.BlsG2Double.RISCV64
