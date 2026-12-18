import Proofs.BlsG2Decode.RISCVPredicate
import Proofs.BlsG2Decode.RISCVCommit

set_option maxRecDepth 23000
set_option maxHeartbeats 6500000

namespace Crypto.BlsG2Decode.RISCV64

open Crypto.RISCV64 (CPU Addr Access MemorySchedule BorrowAgreement)
open Crypto.RISCV64.SailPort (Machine ScalarBoard StateAgrees ScheduledCode)
open Crypto.AES128CTR.RISCV64 (observations runDecoded)
open Crypto.BlsG2Uncompress.RISCV64 (callerBytes)
open Crypto.BlsG2Double (readPoint)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsG2Decode.Image (riscvInstructions)

structure Result (base : Addr) (initial out : CPU) : Prop where
  status : out.reg 10#5 = BlsG2Decode.status (callerBytes initial)
  point : ∀ p, BlsG2Decode.reference (callerBytes initial) = some p → readPoint out.mem (initial.reg 11#5) = p
  frame : ∀ p, (scopeAt base initial).protected p → ¬(fullStack initial).Contains p →
    (BlsG2Decode.reference (callerBytes initial) = none ∨ ¬(callerOutput initial).Contains p) →
    out.mem.cells p = initial.mem.cells p
  pc : out.pc = initial.reg 1#5
  stack : out.reg 2#5 = initial.reg 2#5
  saved : ∀ slot ∈ frameSlots, out.reg slot.register = initial.reg slot.register
  gp : out.reg 3#5 = initial.reg 3#5
  tp : out.reg 4#5 = initial.reg 4#5

theorem reject_result {base : Addr} {initial s t : CPU} (before : Pending base initial s)
    (bad : BlsG2Decode.reference (callerBytes initial) = none) (finish : FinishResult initial s t false)
    (cells : ∀ p, (scopeAt base initial).protected p → t.mem.cells p = s.mem.cells p) :
    Result base initial t := by
  refine ⟨?_, ?_, fun p hp stk _ => (cells p hp).trans (before.outside p hp stk),
    finish.pc,finish.stack,finish.saved,finish.gp.trans before.gp,finish.tp.trans before.tp⟩
  · simpa [BlsG2Decode.status,bad] using finish.status
  · intro p impossible
    rw [bad] at impossible
    cases impossible

theorem accept_result {base : Addr} {initial s t out : CPU} {point : BlsG2Neg.Point}
    (before : Pending base initial s) (h : Resources base initial)
    (good : BlsG2Decode.reference (callerBytes initial) = some point)
    (value : readPoint s.mem (pointSlot initial).base = point)
    (copied : Copied initial s t base) (finish : FinishResult initial t out true)
    (cells : ∀ p, (scopeAt base initial).protected p → out.mem.cells p = t.mem.cells p) :
    Result base initial out := by
  refine ⟨?_, ?_, ?_, finish.pc, finish.stack, finish.saved,
    finish.gp.trans (copied.gp.trans before.gp),finish.tp.trans (copied.tp.trans before.tp)⟩
  · simpa [BlsG2Decode.status,good] using finish.status
  · intro p hp
    have eq : point = p := Option.some.inj (good.symm.trans hp)
    rw [← eq]
    have moved := point_frame (final := out.mem) (start := t.mem) (addr := initial.reg 11#5) h.memory.outputValid
      (fun q hit => cells q (.inr (.inr hit)))
    exact moved.trans (copied.point.trans value)
  · intro p hp stk allow
    have outside : ¬(callerOutput initial).Contains p := by
      rcases allow with impossible | outside
      · rw [good] at impossible
        cases impossible
      · exact outside
    exact (cells p hp).trans ((copied.outside p hp outside).trans (before.outside p hp stk))

theorem retire_reject_pair {base : Addr} {s t a b : CPU}
    {envS : MemorySchedule (scopeAt base s).protected} {envT : MemorySchedule (scopeAt base t).protected}
    {tick : Nat} {m n : Machine}
    (hS : Resources base s) (hT : Resources base t) (same : SamePublic s t)
    (pcS : a.pc = base + 112#64) (pcT : b.pc = base + 112#64)
    (holdS : Pending base s a) (holdT : Pending base t b)
    (badS : BlsG2Decode.reference (callerBytes s) = none) (badT : BlsG2Decode.reference (callerBytes t) = none)
    (readS : ∀ p, (fullStack s).Contains p → a.mem.canRead p 1 = true)
    (readT : ∀ p, (fullStack t).Contains p → b.mem.canRead p 1 = true)
    (boardS : ScalarBoard m) (boardT : ScalarBoard n) (stateS : StateAgrees m a) (stateT : StateAgrees n b) :
    ∃ events mOut nOut u v, events.length ≤ 16 ∧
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
    {tick : Nat} {m n : Machine} {point : BlsG2Neg.Point}
    (hS : Resources base s) (hT : Resources base t) (same : SamePublic s t)
    (pcS : a.pc = base + 54#64) (pcT : b.pc = base + 54#64)
    (holdS : Pending base s a) (holdT : Pending base t b)
    (goodS : BlsG2Decode.reference (callerBytes s) = some point)
    (goodT : BlsG2Decode.reference (callerBytes t) = some point)
    (pointS : readPoint a.mem (pointSlot s).base = point) (pointT : readPoint b.mem (pointSlot t).base = point)
    (readS : ∀ p, (fullStack s).Contains p → a.mem.canRead p 1 = true)
    (readT : ∀ p, (fullStack t).Contains p → b.mem.canRead p 1 = true)
    (writeS : ∀ p, (callerOutput s).Contains p → a.mem.canWrite p 1 = true)
    (writeT : ∀ p, (callerOutput t).Contains p → b.mem.canWrite p 1 = true)
    (boardS : ScalarBoard m) (boardT : ScalarBoard n) (stateS : StateAgrees m a) (stateT : StateAgrees n b) :
    ∃ events mOut nOut u v, events.length ≤ 235 ∧
      Path (scopeAt base s) envS tick m a events mOut u ∧
      Path (scopeAt base t) envT tick n b events nOut v ∧ Result base s u ∧ Result base t v := by
  obtain ⟨m₁,u₁,preS,copyDoneS⟩ := retire_publish (tick := tick) (env := envS)
    pcS holdS hS readS writeS boardS stateS
  obtain ⟨n₁,v₁,preT,copyDoneT⟩ := retire_publish (tick := tick) (env := envT)
    pcT holdT hT readT writeT boardT stateT
  have shared := publish_public (publish_bounds hS.memory holdS) (publish_bounds hT.memory holdT)
    (pcS.trans pcT.symm) (holdS.stack.trans ((congrArg (· - 416#64) same.stack).trans holdT.stack.symm))
    (holdS.destination.trans (same.output.trans holdT.destination.symm))
  rw [← shared] at preT
  let leading := publishTrace a
  have codeS := hS.wrapperAt envS (fun p hit =>
    (copyDoneS.outside p (.inl (.inl hit)) (fun ow => hS.separated p (.inr ow) (.inl hit))).trans
      (holdS.outside p (.inl (.inl hit)) (fun ow => hS.separated p (.inl ow) (.inl hit))))
  have codeT := hT.wrapperAt envT (fun p hit =>
    (copyDoneT.outside p (.inl (.inl hit)) (fun ow => hT.separated p (.inr ow) (.inl hit))).trans
      (holdT.outside p (.inl (.inl hit)) (fun ow => hT.separated p (.inl ow) (.inl hit))))
  have saveS : Saved s u₁ := fun p hit => (copyDoneS.outside p (.inr (.inl (saved_inside hS.memory hit)))
    (fun ow => hS.memory.stackOutput p ⟨saved_inside hS.memory hit,ow⟩)).trans (holdS.saved p hit)
  have saveT : Saved t v₁ := fun p hit => (copyDoneT.outside p (.inr (.inl (saved_inside hT.memory hit)))
    (fun ow => hT.memory.stackOutput p ⟨saved_inside hT.memory hit,ow⟩)).trans (holdT.saved p hit)
  obtain ⟨mOut,u,lastS,abiS,memS⟩ := retire_finish (tick := tick + leading.length) true copyDoneS.pc hS codeS
    (copyDoneS.stack.trans holdS.stack) saveS (preS.read_stack readS) (boardS.of_system preS.system) preS.state
  obtain ⟨nOut,v,lastT,abiT,memT⟩ := retire_finish (tick := tick + leading.length) true copyDoneT.pc hT codeT
    (copyDoneT.stack.trans holdT.stack) saveT (preT.read_stack readT) (boardT.of_system preT.system) preT.state
  have finalTrace := finish_public true (copyDoneS.pc.trans copyDoneT.pc.symm)
    (by rw [copyDoneS.stack,copyDoneT.stack,holdS.stack,holdT.stack,same.stack])
  rw [← finalTrace] at lastT
  refine ⟨leading ++ observations (finish true) u₁,mOut,nOut,u,v,?_,preS.append lastS,preT.append lastT,
    accept_result holdS hS goodS pointS copyDoneS abiS memS,
    accept_result holdT hT goodT pointT copyDoneT abiT memT⟩
  simp only [leading,List.length_append,publish_count,Crypto.AES128CTR.RISCV64.observations_length]
  decide +kernel

#print axioms reject_result
#print axioms accept_result
#print axioms retire_reject_pair
#print axioms retire_accept_pair

end Crypto.BlsG2Decode.RISCV64
