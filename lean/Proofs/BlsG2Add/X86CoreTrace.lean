import Proofs.BlsG2Add.X86Core
import Proofs.BlsG2Add.X86LocalTrace
import Proofs.BlsG2Double.X86Trace

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 7500000

namespace Crypto.BlsG2Add.X86_64

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

open X86 Crypto.Baseline
open Crypto.BlsG2Double (Callee)
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller caller_enter_execution entered_caller_state execute_append)
open Crypto.AES128CTR.X86_64 (observations ctrAccesses caller_enter_public caller_return_public)

structure SamePublic (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  sp : s.regs.get .rsp = t.regs.get .rsp
  first : s.regs.get .rdi = t.regs.get .rdi
  second : s.regs.get .rsi = t.regs.get .rsi
  output : s.regs.get .rdx = t.regs.get .rdx
  link : s.mem.readSize .q (linkRegion s).base = t.mem.readSize .q (linkRegion t).base

theorem SamePublic.layout {s t : Cpu} (same : SamePublic s t) : layout s = layout t := by
  unfold Crypto.BlsG2Add.X86_64.layout
  rw [same.sp,same.first,same.second,same.output]

theorem observe_agrees (ops : List Instr) (s : Cpu)
    (shape : ∀ i ∈ ops, ∀ q, Crypto.P256.ModAdd.X86_64.dataAccesses q i = ctrAccesses q i) :
    wrapperEvents ops s = observations ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons i rest ih =>
    simp only [wrapperEvents,observations,shape i List.mem_cons_self s,
      ih (step i s) (fun j h => shape j (List.mem_cons_of_mem _ h))]

private theorem capture_agrees (s : Cpu) : wrapperEvents capture s = observations capture s := by
  apply observe_agrees
  intro i h q
  have kind : i ∈ [⟨.push .q (.reg .rbx),1⟩,⟨.push .q (.reg .rbp),1⟩,⟨.push .q (.reg .r12),2⟩,
      ⟨.push .q (.reg .r13),2⟩,⟨.push .q (.reg .r14),2⟩,⟨.push .q (.reg .r15),2⟩,
      ⟨.bin .sub .q (.reg .rsp) (.imm 1064#64),7⟩,
      Crypto.KzgBitReversal.X86_64.move .rbx .rdi,Crypto.KzgBitReversal.X86_64.move .rbp .rsi,
      Crypto.KzgBitReversal.X86_64.move .r12 .rdx] := h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at kind
  rcases kind with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

private theorem capture_public {s t : Cpu} (same : SamePublic s t) (ls : s.ms = none) (lt : t.ms = none) :
    wrapperEvents capture s = wrapperEvents capture t := by
  rw [capture_agrees,capture_agrees,capture,Crypto.AES128CTR.X86_64.observations_append,
    Crypto.AES128CTR.X86_64.observations_append, caller_enter_public 1064#64 7 same.pc same.sp ls lt,
    caller_enter_execution _ _ _ ls, caller_enter_execution _ _ _ lt]
  have left := entered_caller_state s 1064#64 7
  have right := entered_caller_state t 1064#64 7
  have now : (enteredCaller s 1064#64 7).rip = (enteredCaller t 1064#64 7).rip := by rw [left.2.1,right.2.1,same.pc]
  have moves (q : Cpu) (live : q.ms = none) :
      observations [Crypto.KzgBitReversal.X86_64.move .rbx .rdi,Crypto.KzgBitReversal.X86_64.move .rbp .rsi,
        Crypto.KzgBitReversal.X86_64.move .r12 .rdx] q =
        [(q.rip,Crypto.KzgBitReversal.X86_64.move .rbx .rdi,[]),
         (q.rip+3#64,Crypto.KzgBitReversal.X86_64.move .rbp .rsi,[]),
         (q.rip+6#64,Crypto.KzgBitReversal.X86_64.move .r12 .rdx,[])] := by
    change observations [Crypto.Poly1305.X86_64.move .rbx .rdi,Crypto.Poly1305.X86_64.move .rbp .rsi,
      Crypto.Poly1305.X86_64.move .r12 .rdx] q = _
    let a := step (Crypto.Poly1305.X86_64.move .rbx .rdi) q
    let b := step (Crypto.Poly1305.X86_64.move .rbp .rsi) a
    have first : a = _ := Crypto.Poly1305.X86_64.move_effect q .rbx .rdi live
    have second : b = _ := Crypto.Poly1305.X86_64.move_effect a .rbp .rsi (by rw [first]; exact live)
    change [(q.rip,_,[]),(a.rip,_,[]),(b.rip,_,[])] = _
    rw [second,first,BitVec.add_assoc]
    rfl
  rw [moves _ (left.1.trans ls),moves _ (right.1.trans lt),now]

private theorem args_public (stage : Stage) {s t : Cpu} (pc : s.rip = t.rip)
    (ls : s.ms = none) (lt : t.ms = none) :
    wrapperEvents (arguments stage) s = wrapperEvents (arguments stage) t := by
  rcases stage with ⟨op, i, a, b⟩
  by_cases unary : (Stage.mk op i a b).callee = .square <;> cases a <;> cases b <;>
    simp (config := {decide := true}) [wrapperEvents,arguments,address,unary,Crypto.BlsFp2Neg.X86_64.lea_reg,
      ls,lt,pc,Crypto.P256.ModAdd.X86_64.dataAccesses,Crypto.X86_64.dataAccesses]

private theorem body_public {s t : Cpu} {a b : Authority} {e f : List Event} {which : Callee}
    (pc : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp)
    (destination : s.regs.get (if which = .square then .rsi else .rdx) =
      t.regs.get (if which = .square then .rsi else .rdx))
    (left : s.regs.get .rdi = t.regs.get .rdi)
    (right : which ≠ .square → s.regs.get .rsi = t.regs.get .rsi)
    (link : s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp))
    (one : LeafTrace s a which e) (two : LeafTrace t b which f) : e = f := by
  cases one with
  | add inv hs run => cases two with
    | add other ht trace =>
      have sameBase := inv.pc.symm.trans ((congrArg Cpu.rip hs).trans (pc.trans
        ((congrArg Cpu.rip ht).symm.trans other.pc)))
      cases sameBase
      apply BlsFp2AddStandard.X86_64.paired run trace
      rw [hs, ht]
      exact ⟨stack, left, right (by decide), destination, link⟩
  | sub inv hs run => cases two with
    | sub other ht trace =>
      have sameBase := inv.pc.symm.trans ((congrArg Cpu.rip hs).trans (pc.trans
        ((congrArg Cpu.rip ht).symm.trans other.pc)))
      cases sameBase
      apply BlsFp2SubStandard.X86_64.paired run trace
      rw [hs, ht]
      exact ⟨stack, left, right (by decide), destination, link⟩
  | mul inv hs run => cases two with
    | mul other ht trace =>
      have sameBase := inv.pc.symm.trans ((congrArg Cpu.rip hs).trans (pc.trans
        ((congrArg Cpu.rip ht).symm.trans other.pc)))
      cases sameBase
      have same : BlsFp2MulStandard.X86_64.SamePublic inv.cpu other.cpu := by
        rw [hs, ht]
        exact ⟨pc, stack, destination, right (by decide), left, link⟩
      exact BlsFp2MulStandard.X86_64.public_trace inv other same (hs.symm ▸ run) (ht.symm ▸ trace)
  | square inv hs run => cases two with
    | square other ht trace =>
      have sameBase := inv.pc.symm.trans ((congrArg Cpu.rip hs).trans (pc.trans
        ((congrArg Cpu.rip ht).symm.trans other.pc)))
      cases sameBase
      have same : BlsFp2SquareStandard.X86_64.SamePublic inv.cpu other.cpu := by
        rw [hs, ht]
        exact ⟨pc, stack, destination, left, link⟩
      exact BlsFp2SquareStandard.X86_64.public_trace inv other same (hs.symm ▸ run) (ht.symm ▸ trace)

private theorem site_public {base : Val} {a b : Invocation base} (same : SamePublic a.cpu b.cpu)
    {stage : Stage} {off : Nat} {s t : Cpu} {e f : List Event}
    (aPtr : Pointers (layout a.cpu) s) (bPtr : Pointers (layout b.cpu) t)
    (atS : s.rip = base+BitVec.ofNat 64 (off-argumentBytes stage)) (atT : t.rip = base+BitVec.ofNat 64 (off-argumentBytes stage))
    (ls : s.ms = none) (lt : t.ms = none)
    (one : StageWalk a stage off s e) (two : StageWalk b stage off t f) : e = f := by
  obtain ⟨x,z,_,rfl,whereA,entryA,linkA,bodyA,rfl⟩ := one.fragments
  obtain ⟨y,w,_,rfl,whereB,entryB,linkB,bodyB,rfl⟩ := two.fragments
  have pc := atS.trans atT.symm
  have aArgs := argument_effect stage s ls
  have bArgs := argument_effect stage t lt
  have stackEq : (layout a.cpu).work = (layout b.cpu).work := congrArg Layout.work same.layout
  have preparedSP : (prepared stage s).regs.get .rsp = (prepared stage t).regs.get .rsp := by
    rw [aArgs.workspace,bArgs.workspace,aPtr.workspace,bPtr.workspace,stackEq]
  have preparedPC : (prepared stage s).rip = (prepared stage t).rip := by rw [aArgs.pc,bArgs.pc,pc]
  have stack := whereA.stack.trans ((congrArg (· - 8#64) stackEq).trans whereB.stack.symm)
  have dst := whereA.output.trans ((congrArg (fun l => (workSlot l stage.output).base) same.layout).trans whereB.output.symm)
  have lhs := whereA.left.trans ((congrArg (fun l => (operandRegion l stage.left).base) same.layout).trans whereB.left.symm)
  have rhs (binary : stage.callee ≠ .square) := (whereA.right binary).trans
    ((congrArg (fun l => (operandRegion l stage.right).base) same.layout).trans (whereB.right binary).symm)
  have child := body_public (entryA.trans entryB.symm) stack dst lhs rhs (linkA.trans linkB.symm) bodyA bodyB
  rw [args_public stage pc ls lt, preparedPC, preparedSP, child]

private theorem stages_public {base : Val} {a b : Invocation base} (same : SamePublic a.cpu b.cpu)
    {s t outA outB : Cpu} {plan : List (Stage × Nat)} {es fs : List Event}
    (one : StagesWalk a plan s es outA) (two : StagesWalk b plan t fs outB) : es = fs := by
  induction one generalizing t fs outB with
  | nil => cases two; rfl
  | cons ptr pc live head _ ih =>
    cases two with
    | cons ptr' pc' live' tail rest =>
      exact congrArg₂ List.append (site_public same ptr ptr' pc pc' live live' head tail) (ih rest)

theorem core_public {base : Val} {a b : Invocation base} (same : SamePublic a.cpu b.cpu)
    {u v : Cpu} {x y : List Event} (one : CoreRoute a u x) (two : CoreRoute b v y) : x = y := by
  obtain ⟨p,e,f,projectP,readyP,computeP,rfl⟩ := one.path
  obtain ⟨q,g,h,projectQ,readyQ,computeQ,rfl⟩ := two.path
  have here := readyP.ready.pc.trans readyQ.ready.pc.symm
  have sameSP := readyP.ready.pointers.workspace.trans
    ((congrArg Layout.work same.layout).trans readyQ.ready.pointers.workspace.symm)
  have first := compare_public 192 288 .r14 readyP.ready.live readyQ.ready.live here sameSP
  have l := comparison_value p 192 288 .r14 readyP.ready.live
  have r := comparison_value q 192 288 .r14 readyQ.ready.live
  have atMiddle : (xCompared p).rip = (xCompared q).rip :=
    l.2.2.1.trans ((congrArg (·+236#64) here).trans r.2.2.1.symm)
  have spMiddle : (xCompared p).regs.get .rsp = (xCompared q).regs.get .rsp :=
    (comparison_keeps p 192 288 .r14 .rsp readyP.ready.live
      (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (sameSP.trans (comparison_keeps q 192 288 .r14 .rsp readyQ.ready.live
        (by decide) (by decide) (by decide) (by decide) (by decide)).symm)
  have second := compare_public 384 480 .r15 l.2.2.2 r.2.2.2 atMiddle spMiddle
  have next : selectorEvents (compareCode 384 480 .r15) (xCompared p) =
      selectorEvents (compareCode 384 480 .r15) (xCompared q) := second
  rw [capture_public same a.live b.live,stages_public same projectP projectQ,first,next,
    stages_public same computeP computeQ]

end Crypto.BlsG2Add.X86_64
