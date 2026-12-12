import Proofs.BlsKeyValidatePoint.RISCVSubgroupCall

set_option maxRecDepth 23000
set_option maxHeartbeats 6500000

namespace Crypto.BlsKeyValidatePoint.RISCV64

open Crypto.RISCV64 (CPU Addr Access MemorySchedule BorrowAgreement)
open Crypto.RISCV64.SailPort (Machine ScalarBoard StateAgrees ScheduledCode)
open Crypto.AES128CTR.RISCV64 (observations runDecoded)
open Crypto.BlsG1Uncompress.RISCV64 (SamePublic callerBytes readPoint)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsKeyValidatePoint.Image (riscvInstructions)

structure Result (base : Addr) (initial out : CPU) : Prop where
  status : out.reg 10#5 = BlsKeyValidatePoint.status (callerBytes initial)
  point : ∀ p, BlsKeyValidatePoint.reference (callerBytes initial) = some p → readPoint out.mem (initial.reg 11#5) = p
  frame : ∀ p, (scopeAt base initial).protected p → ¬(fullStack initial).Contains p →
    (BlsKeyValidatePoint.reference (callerBytes initial) = none ∨ ¬(callerOutput initial).Contains p) →
    out.mem.cells p = initial.mem.cells p
  pc : out.pc = initial.reg 1#5
  stack : out.reg 2#5 = initial.reg 2#5
  saved : ∀ slot ∈ frameSlots, out.reg slot.register = initial.reg slot.register
  gp : out.reg 3#5 = initial.reg 3#5
  tp : out.reg 4#5 = initial.reg 4#5

theorem reject_result {base : Addr} {initial s t : CPU} (before : Pending base initial s)
    (bad : BlsKeyValidatePoint.reference (callerBytes initial) = none) (finish : FinishResult initial s t false)
    (cells : ∀ p, (scopeAt base initial).protected p → t.mem.cells p = s.mem.cells p) :
    Result base initial t := by
  refine ⟨?_, ?_, fun p hp stk _ => (cells p hp).trans (before.outside p hp stk),
    finish.pc,finish.stack,finish.saved,finish.gp.trans before.gp,finish.tp.trans before.tp⟩
  · simpa [BlsKeyValidatePoint.status,bad] using finish.status
  · intro p impossible
    rw [bad] at impossible
    cases impossible

theorem accept_result {base : Addr} {initial s t out : CPU} {point : BlsG1Neg.Point}
    (before : Pending base initial s) (h : Resources base initial)
    (good : BlsKeyValidatePoint.reference (callerBytes initial) = some point)
    (value : readPoint s.mem (pointSlot initial).base = point)
    (copied : Copied initial s t base) (finish : FinishResult initial t out true)
    (cells : ∀ p, (scopeAt base initial).protected p → out.mem.cells p = t.mem.cells p) :
    Result base initial out := by
  refine ⟨?_, ?_, ?_, finish.pc, finish.stack, finish.saved,
    finish.gp.trans (copied.gp.trans before.gp),finish.tp.trans (copied.tp.trans before.tp)⟩
  · simpa [BlsKeyValidatePoint.status,good] using finish.status
  · intro p hp
    have eq : point = p := Option.some.inj (good.symm.trans hp)
    rw [← eq]
    have moved := same_point_cells (a := out) (b := t) h.memory.outputValid
      (fun q hit => cells q (.inr (.inr hit)))
    exact moved.trans (copied.point.trans value)
  · intro p hp stk allow
    have outside : ¬(callerOutput initial).Contains p := by
      rcases allow with impossible | outside
      · rw [good] at impossible
        cases impossible
      · exact outside
    exact (cells p hp).trans ((copied.outside p hp outside).trans (before.outside p hp stk))

theorem retire_copy_args {base : Addr} {initial s : CPU} {env : MemorySchedule (scopeAt base initial).protected}
    {tick : Nat} {machine : Machine} (pc : s.pc = base + 82#64) (before : Pending base initial s)
    (h : Resources base initial) (board : ScalarBoard machine) (state : StateAgrees machine s) :
    ∃ n t, Path (scopeAt base initial) env tick machine s (observations copyArgs s) n t ∧
      Pending base initial t ∧ t.pc = base + 88#64 ∧ CopyReady initial t ∧
      readPoint t.mem (pointSlot initial).base = readPoint s.mem (pointSlot initial).base := by
  obtain ⟨n,t,path,agree⟩ := retire_no_data copy_fragments.1 pc (by decide +kernel)
    (copy_args_public rfl rfl rfl) h (before.code h env) board state
  obtain ⟨whereNow,source,dst,count,mem,regs⟩ := copy_args s
  have keep (p : Addr) (held : (scopeAt base initial).protected p) : t.mem.cells p = s.mem.cells p :=
    (agree.memory p held).symm.trans (congrArg (·.cells p) mem)
  have stable (r : Crypto.RISCV64.Reg) (a : r ≠ 29) (b : r ≠ 30) (c : r ≠ 7) : t.reg r = s.reg r :=
    (native_agree_reg agree r).trans (regs r a b c)
  have next := before.advance h.memory (stable _ (by decide) (by decide) (by decide))
    (stable _ (by decide) (by decide) (by decide)) (stable _ (by decide) (by decide) (by decide))
    (stable _ (by decide) (by decide) (by decide)) (fun p q _ => keep p q)
  have fromStack : s.reg 2#5 = (pointSlot initial).base := by
    rw [before.stack]
    unfold pointSlot Crypto.BlsFp12Conjugate.slice fullStack
    dsimp only
    bv_omega
  exact ⟨n,t,path,next,agree.pc.symm.trans (whereNow.trans (by rw [pc]; bv_omega)),
    ⟨(native_agree_reg agree _).trans (source.trans fromStack),
      (native_agree_reg agree _).trans (dst.trans before.destination),
      (native_agree_reg agree _).trans count,next.stack⟩,
    same_point_cells (point_slot_valid h.memory) (fun p hit => keep p (.inr (.inl (point_slot_inside h.memory hit))))⟩

theorem retire_reject_pair {base : Addr} {s t a b : CPU}
    {envS : MemorySchedule (scopeAt base s).protected} {envT : MemorySchedule (scopeAt base t).protected}
    {tick : Nat} {m n : Machine}
    (hS : Resources base s) (hT : Resources base t) (same : SamePublic s t)
    (pcS : a.pc = base + 138#64) (pcT : b.pc = base + 138#64)
    (holdS : Pending base s a) (holdT : Pending base t b)
    (badS : BlsKeyValidatePoint.reference (callerBytes s) = none) (badT : BlsKeyValidatePoint.reference (callerBytes t) = none)
    (readS : ∀ p, (fullStack s).Contains p → a.mem.canRead p 1 = true)
    (readT : ∀ p, (fullStack t).Contains p → b.mem.canRead p 1 = true)
    (boardS : ScalarBoard m) (boardT : ScalarBoard n) (stateS : StateAgrees m a) (stateT : StateAgrees n b) :
    ∃ events mOut nOut u v, events.length ≤ 129 ∧
      Path (scopeAt base s) envS tick m a events mOut u ∧
      Path (scopeAt base t) envT tick n b events nOut v ∧ Result base s u ∧ Result base t v := by
  obtain ⟨mOut,u,left,abiS,memS⟩ := retire_finish (tick := tick) false pcS hS (holdS.code hS envS)
    holdS.stack holdS.saved readS boardS stateS
  obtain ⟨nOut,v,right,abiT,memT⟩ := retire_finish (tick := tick) false pcT hT (holdT.code hT envT)
    holdT.stack holdT.saved readT boardT stateT
  have trace := finish_public false (pcS.trans pcT.symm) (by rw [holdS.stack,holdT.stack,same.stack])
  rw [← trace] at right
  exact ⟨_,mOut,nOut,u,v,by rw [Crypto.AES128CTR.RISCV64.observations_length]; decide +kernel,
    left,right,reject_result holdS badS abiS memS,reject_result holdT badT abiT memT⟩

theorem retire_accept_pair {base : Addr} {s t a b : CPU}
    {envS : MemorySchedule (scopeAt base s).protected} {envT : MemorySchedule (scopeAt base t).protected}
    {tick : Nat} {m n : Machine} {point : BlsG1Neg.Point}
    (hS : Resources base s) (hT : Resources base t) (same : SamePublic s t)
    (pcS : a.pc = base + 82#64) (pcT : b.pc = base + 82#64)
    (holdS : Pending base s a) (holdT : Pending base t b)
    (goodS : BlsKeyValidatePoint.reference (callerBytes s) = some point)
    (goodT : BlsKeyValidatePoint.reference (callerBytes t) = some point)
    (pointS : readPoint a.mem (pointSlot s).base = point) (pointT : readPoint b.mem (pointSlot t).base = point)
    (readS : ∀ p, (fullStack s).Contains p → a.mem.canRead p 1 = true)
    (readT : ∀ p, (fullStack t).Contains p → b.mem.canRead p 1 = true)
    (writeS : ∀ p, (callerOutput s).Contains p → a.mem.canWrite p 1 = true)
    (writeT : ∀ p, (callerOutput t).Contains p → b.mem.canWrite p 1 = true)
    (boardS : ScalarBoard m) (boardT : ScalarBoard n) (stateS : StateAgrees m a) (stateT : StateAgrees n b) :
    ∃ events mOut nOut u v, events.length ≤ 129 ∧
      Path (scopeAt base s) envS tick m a events mOut u ∧
      Path (scopeAt base t) envT tick n b events nOut v ∧ Result base s u ∧ Result base t v := by
  obtain ⟨m₀,u₀,argsS,prepS,pc₀S,copyS,scratchS⟩ := retire_copy_args (tick := tick) pcS holdS hS boardS stateS
  obtain ⟨n₀,v₀,argsT,prepT,pc₀T,copyT,scratchT⟩ := retire_copy_args (tick := tick) pcT holdT hT boardT stateT
  have argsTrace := copy_args_public (pcS.trans pcT.symm) (by rw [holdS.stack,holdT.stack,same.stack])
    (by rw [holdS.destination,holdT.destination,same.output])
  rw [← argsTrace] at argsT
  let first := observations copyArgs a
  obtain ⟨m₁,u₁,copyRunS,copyDoneS⟩ := retire_copy_commit (tick := tick + first.length) pc₀S copyS
    hS (prepS.code hS envS) (argsS.read_stack readS)
    (fun p hit => (argsS.run.grants p (.inr (.inr hit))).1.trans (writeS p hit))
    (boardS.of_system argsS.system) argsS.state
  obtain ⟨n₁,v₁,copyRunT,copyDoneT⟩ := retire_copy_commit (tick := tick + first.length) pc₀T copyT
    hT (prepT.code hT envT) (argsT.read_stack readT)
    (fun p hit => (argsT.run.grants p (.inr (.inr hit))).1.trans (writeT p hit))
    (boardT.of_system argsT.system) argsT.state
  obtain ⟨sv,dv,disj⟩ := copy_bounds hS.memory copyS
  obtain ⟨tv,ev,oth⟩ := copy_bounds hT.memory copyT
  have srcEq : u₀.reg 29#5 = v₀.reg 29#5 := by
    rw [copyS.source,copyT.source]
    simp only [pointSlot,Crypto.BlsFp12Conjugate.slice,fullStack,same.stack]
  have copyTraceEq := copy_trace_public copyS.count copyT.count sv dv disj tv ev oth
    (pc₀S.trans pc₀T.symm) srcEq (by rw [copyS.destination,copyT.destination,same.output]) (n := 18) (by decide)
  rw [← copyTraceEq] at copyRunT
  let leading := first ++ copyTrace u₀ 18
  have preS : Path (scopeAt base s) envS tick m a leading m₁ u₁ := argsS.append copyRunS
  have preT : Path (scopeAt base t) envT tick n b leading n₁ v₁ := argsT.append copyRunT
  have codeS := hS.wrapperAt envS (fun p hit =>
    (copyDoneS.outside p (.inl (.inl hit)) (fun ow => hS.separated p (.inr ow) (.inl hit))).trans
      (prepS.outside p (.inl (.inl hit)) (fun ow => hS.separated p (.inl ow) (.inl hit))))
  have codeT := hT.wrapperAt envT (fun p hit =>
    (copyDoneT.outside p (.inl (.inl hit)) (fun ow => hT.separated p (.inr ow) (.inl hit))).trans
      (prepT.outside p (.inl (.inl hit)) (fun ow => hT.separated p (.inl ow) (.inl hit))))
  have saveS : Saved s u₁ := fun p hit => (copyDoneS.outside p (.inr (.inl (saved_inside hS.memory hit)))
    (fun ow => hS.memory.stackOutput p ⟨saved_inside hS.memory hit,ow⟩)).trans (prepS.saved p hit)
  have saveT : Saved t v₁ := fun p hit => (copyDoneT.outside p (.inr (.inl (saved_inside hT.memory hit)))
    (fun ow => hT.memory.stackOutput p ⟨saved_inside hT.memory hit,ow⟩)).trans (prepT.saved p hit)
  obtain ⟨mOut,u,lastS,abiS,memS⟩ := retire_finish (tick := tick + leading.length) true copyDoneS.pc hS codeS
    (copyDoneS.stack.trans prepS.stack) saveS (preS.read_stack readS) (boardS.of_system preS.system) preS.state
  obtain ⟨nOut,v,lastT,abiT,memT⟩ := retire_finish (tick := tick + leading.length) true copyDoneT.pc hT codeT
    (copyDoneT.stack.trans prepT.stack) saveT (preT.read_stack readT) (boardT.of_system preT.system) preT.state
  have finalTrace := finish_public true (copyDoneS.pc.trans copyDoneT.pc.symm)
    (by rw [copyDoneS.stack,copyDoneT.stack,prepS.stack,prepT.stack,same.stack])
  rw [← finalTrace] at lastT
  refine ⟨leading ++ observations (finish true) u₁,mOut,nOut,u,v,?_,preS.append lastS,preT.append lastT,
    accept_result prepS hS goodS (scratchS.trans pointS) copyDoneS abiS memS,
    accept_result prepT hT goodT (scratchT.trans pointT) copyDoneT abiT memT⟩
  simp only [leading,first,List.length_append,copy_trace_length,Crypto.AES128CTR.RISCV64.observations_length]
  decide +kernel

end Crypto.BlsKeyValidatePoint.RISCV64
