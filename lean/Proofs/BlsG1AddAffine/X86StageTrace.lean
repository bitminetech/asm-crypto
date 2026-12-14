import Proofs.BlsG1AddAffine.X86UsePlan
import Proofs.BlsG1Double.X86StandardTrace
import Proofs.AES128CTR.X86FrameTrace
import Proofs.BlsFpMul.X86StandardAccess

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 7000000

namespace Crypto.BlsG1AddAffine.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG1Double (Operation)
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller caller_enter_execution entered_caller_state
  execute_append move move_effect loadWord load_word_effect saveWord)
open Crypto.HMACSHA256.X86_64 (returnCode returnSlots popInstruction)
open Crypto.AES128CTR.X86_64 (observations ctrAccesses caller_enter_public caller_return_public)

structure SamePublic (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  sp : s.regs.get .rsp = t.regs.get .rsp
  first : s.regs.get .rdi = t.regs.get .rdi
  firstValue : BlsG1Double.readPoint (Crypto.X86_64.byteView s.mem) (layout s).first =
    BlsG1Double.readPoint (Crypto.X86_64.byteView t.mem) (layout t).first
  secondValue : readAffine (Crypto.X86_64.byteView s.mem) (layout s).second =
    readAffine (Crypto.X86_64.byteView t.mem) (layout t).second
  second : s.regs.get .rsi = t.regs.get .rsi
  dst : s.regs.get .rdx = t.regs.get .rdx
  link : s.mem.readSize .q (linkRegion s).base = t.mem.readSize .q (linkRegion t).base

theorem SamePublic.layout {s t : Cpu} (same : SamePublic s t) : layout s = layout t := by
  unfold Crypto.BlsG1AddAffine.X86_64.layout
  rw [same.sp,same.first,same.second,same.dst]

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
      ⟨.bin .sub .q (.reg .rsp) (.imm 632#64),7⟩,
      Crypto.KzgBitReversal.X86_64.move .rbx .rdx,Crypto.KzgBitReversal.X86_64.move .rbp .rdi,Crypto.KzgBitReversal.X86_64.move .r12 .rsi] := h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at kind
  rcases kind with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem capture_public {s t : Cpu} (same : SamePublic s t) (ls : s.ms = none) (lt : t.ms = none) :
    wrapperEvents capture s = wrapperEvents capture t := by
  have form : capture = callerEnter 632#64 7 ++ [Crypto.KzgBitReversal.X86_64.move .rbx .rdx,
      Crypto.KzgBitReversal.X86_64.move .rbp .rdi,Crypto.KzgBitReversal.X86_64.move .r12 .rsi] := rfl
  rw [capture_agrees,capture_agrees,form,Crypto.AES128CTR.X86_64.observations_append,
    Crypto.AES128CTR.X86_64.observations_append, caller_enter_public 632#64 7 same.pc same.sp ls lt,
    caller_enter_execution _ _ _ ls, caller_enter_execution _ _ _ lt]
  have left := entered_caller_state s 632#64 7
  have right := entered_caller_state t 632#64 7
  have now : (enteredCaller s 632#64 7).rip = (enteredCaller t 632#64 7).rip := by rw [left.2.1,right.2.1,same.pc]
  have moves (q : Cpu) (live : q.ms = none) :
      observations [Crypto.KzgBitReversal.X86_64.move .rbx .rdx,Crypto.KzgBitReversal.X86_64.move .rbp .rdi,Crypto.KzgBitReversal.X86_64.move .r12 .rsi] q =
        [(q.rip,Crypto.KzgBitReversal.X86_64.move .rbx .rdx,[]),
         (q.rip+3#64,Crypto.KzgBitReversal.X86_64.move .rbp .rdi,[]),
         (q.rip+6#64,Crypto.KzgBitReversal.X86_64.move .r12 .rsi,[])] := by
    change observations [Crypto.Poly1305.X86_64.move .rbx .rdx,Crypto.Poly1305.X86_64.move .rbp .rdi,Crypto.Poly1305.X86_64.move .r12 .rsi] q = _
    have noAccess (u : Cpu) (d r : GPR) : ctrAccesses u (move d r) = some [] := rfl
    simp (disch := exact live) only [observations,move_effect,noAccess,Option.getD_some]
    rw [BitVec.add_assoc]
    rfl
  rw [moves _ (left.1.trans ls),moves _ (right.1.trans lt),now]

private theorem args_public (stage : Stage) {s t : Cpu} (pc : s.rip = t.rip)
    (ls : s.ms = none) (lt : t.ms = none) :
    wrapperEvents (arguments stage) s = wrapperEvents (arguments stage) t := by
  rcases stage with ⟨_,_,a,b⟩
  cases a <;> cases b <;>
    simp (config := {decide := true}) [wrapperEvents,arguments,address,Crypto.BlsFp2Neg.X86_64.lea_reg,
      ls,lt,pc,Crypto.P256.ModAdd.X86_64.dataAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess]

private theorem body_public {base : Val} {a b : Invocation base} {s t : Cpu} {e f : List Event}
    (op : Operation) (pc : s.rip = t.rip) (pcA : s.rip = (match op with
      | .add => Image.add | .sub => Image.sub | .mul => Image.mul).address base)
    (ptr : Crypto.BlsFpMul.X86_64.StandardCall.PublicPointers s t)
    (one : LeafReplay a op s e) (two : LeafReplay b op t f) : e = f := by
  cases op with
  | add =>
    exact Crypto.BlsFpAdd.X86_64.Standard.entry_public one.native two.native one.active two.active
      ⟨pc,ptr.left,ptr.right,ptr.result,ptr.stack⟩ pcA
  | sub =>
    exact Crypto.BlsFpSub.X86_64.Standard.entry_public one.native two.native one.active two.active
      ⟨pc,ptr.left,ptr.right,ptr.result,ptr.stack⟩ pcA
  | mul =>
    obtain ⟨inputs,x⟩ := one.native
    obtain ⟨inputs',y⟩ := two.native
    rw [x,y]
    exact Crypto.BlsFpMul.X86_64.StandardCall.public_trace inputs inputs' ptr

private theorem site_public {base : Val} {a b : Invocation base} (same : SamePublic a.cpu b.cpu)
    {stage : Stage} {off : Nat} {s t : Cpu} {e f : List Event}
    (aPtr : Pointers (layout a.cpu) s) (bPtr : Pointers (layout b.cpu) t)
    (atS : s.rip = base+BitVec.ofNat 64 (off-argumentBytes stage)) (atT : t.rip = base+BitVec.ofNat 64 (off-argumentBytes stage))
    (ls : s.ms = none) (lt : t.ms = none)
    (one : StageWalk a stage off s e) (two : StageWalk b stage off t f) : e = f := by
  obtain ⟨_,_,_,_,rfl,whereA,entryA,bodyA,rfl⟩ := one.fragments
  obtain ⟨_,_,_,_,rfl,whereB,entryB,bodyB,rfl⟩ := two.fragments
  have pc := atS.trans atT.symm
  have aArgs := argument_effect stage s ls
  have bArgs := argument_effect stage t lt
  have stackEq : (layout a.cpu).work = (layout b.cpu).work := congrArg Layout.work same.layout
  have preparedSP : (prepared stage s).regs.get .rsp = (prepared stage t).regs.get .rsp := by
    rw [aArgs.workspace,bArgs.workspace,aPtr.workspace,bPtr.workspace,stackEq]
  have preparedPC : (prepared stage s).rip = (prepared stage t).rip := by rw [aArgs.pc,bArgs.pc,pc]
  have ptr : Crypto.BlsFpMul.X86_64.StandardCall.PublicPointers (nestedEntry base stage off s) (nestedEntry base stage off t) := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [whereA.stack,whereB.stack,stackEq]
    · rw [whereA.destination,whereB.destination,same.layout]
    · rw [whereA.left,whereB.left,same.layout]
    · rw [whereA.right,whereB.right,same.layout]
  have loc : (nestedEntry base stage off s).rip = (match stage.operation with
      | .add => Image.add | .sub => Image.sub | .mul => Image.mul).address base := by
    rw [entryA]
    cases h : stage.operation <;> simp only [callee,h,delta,Image.address]
  rw [args_public stage pc ls lt,preparedPC,preparedSP,body_public stage.operation (entryA.trans entryB.symm) loc ptr bodyA bodyB]

theorem stages_public {base : Val} {a b : Invocation base} (same : SamePublic a.cpu b.cpu)
    {s t outA outB : Cpu} {plan : List (Stage × Nat)} {es fs : List Event}
    (one : StagesWalk a plan s es outA) (two : StagesWalk b plan t fs outB) : es = fs := by
  induction one generalizing t fs outB with
  | nil => cases two; rfl
  | cons ptr pc live head _ ih =>
    cases two with
    | cons ptr' pc' live' tail rest =>
      exact congrArg₂ List.append (site_public same ptr ptr' pc pc' live live' head tail) (ih rest)

end Crypto.BlsG1AddAffine.X86_64
