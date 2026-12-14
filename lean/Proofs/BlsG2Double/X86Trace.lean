import Proofs.BlsG2Double.X86Serial
import Proofs.AES128CTR.X86FrameTrace
import Proofs.BlsFpMul.X86Access

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 400000

namespace Crypto.BlsG2Double.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller caller_enter_execution entered_caller_state
  execute_append loadWord load_word_effect saveWord)
open Crypto.BlsFpPow.X86_64.Standard (zeroStatus cleared clear_effect)
open Crypto.HMACSHA256.X86_64 (returnCode returnSlots popInstruction)
open Crypto.AES128CTR.X86_64 (observations ctrAccesses caller_enter_public caller_return_public)

structure SamePublic (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  sp : s.regs.get .rsp = t.regs.get .rsp
  src : s.regs.get .rdi = t.regs.get .rdi
  dst : s.regs.get .rsi = t.regs.get .rsi
  link : s.mem.readSize .q (linkRegion s).base = t.mem.readSize .q (linkRegion t).base

theorem SamePublic.layout {s t : Cpu} (same : SamePublic s t) : layout s = layout t := by
  unfold Crypto.BlsG2Double.X86_64.layout
  rw [same.sp,same.src,same.dst]

private theorem observe_agrees (ops : List Instr) (s : Cpu)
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
      ⟨.bin .sub .q (.reg .rsp) (.imm 488#64),7⟩,
      Crypto.KzgBitReversal.X86_64.move .rbx .rsi,Crypto.KzgBitReversal.X86_64.move .rbp .rdi] := h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at kind
  rcases kind with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

private theorem release_agrees (s : Cpu) : wrapperEvents release s = observations release s := by
  apply observe_agrees
  intro i h q
  have kind : i ∈ [zeroStatus,⟨.bin .add .q (.reg .rsp) (.imm 488#64),7⟩,popInstruction (.r15,2),
      popInstruction (.r14,2),popInstruction (.r13,2),popInstruction (.r12,2),
      popInstruction (.rbp,1),popInstruction (.rbx,1),⟨.ret,1⟩] := h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at kind
  rcases kind with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

private theorem capture_public {s t : Cpu} (same : SamePublic s t) (ls : s.ms = none) (lt : t.ms = none) :
    wrapperEvents capture s = wrapperEvents capture t := by
  rw [capture_agrees,capture_agrees,capture,Crypto.AES128CTR.X86_64.observations_append,
    Crypto.AES128CTR.X86_64.observations_append, caller_enter_public 488#64 7 same.pc same.sp ls lt,
    caller_enter_execution _ _ _ ls, caller_enter_execution _ _ _ lt]
  have left := entered_caller_state s 488#64 7
  have right := entered_caller_state t 488#64 7
  have now : (enteredCaller s 488#64 7).rip = (enteredCaller t 488#64 7).rip := by rw [left.2.1,right.2.1,same.pc]
  have moves (q : Cpu) (live : q.ms = none) :
      observations [Crypto.KzgBitReversal.X86_64.move .rbx .rsi,Crypto.KzgBitReversal.X86_64.move .rbp .rdi] q =
        [(q.rip,Crypto.KzgBitReversal.X86_64.move .rbx .rsi,[]),
         (q.rip+3#64,Crypto.KzgBitReversal.X86_64.move .rbp .rdi,[])] := by
    change observations [Crypto.Poly1305.X86_64.move .rbx .rsi,Crypto.Poly1305.X86_64.move .rbp .rdi] q = _
    simp only [observations,Crypto.Poly1305.X86_64.move_effect _ _ _ live]
    rfl
  rw [moves _ (left.1.trans ls),moves _ (right.1.trans lt),now]

private theorem args_public (stage : Stage) {s t : Cpu} (pc : s.rip = t.rip)
    (ls : s.ms = none) (lt : t.ms = none) :
    wrapperEvents (arguments stage) s = wrapperEvents (arguments stage) t := by
  rcases stage with ⟨op, i, a, b⟩
  by_cases unary : callee ⟨op, i, a, b⟩ = .square <;> cases a <;> cases b <;>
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
  have rhs (binary : callee stage ≠ .square) := (whereA.right binary).trans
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

private theorem scan_word_public {s t : Cpu} (pc : s.rip = t.rip) (address : s.regs.get .rcx = t.regs.get .rcx)
    (ls : s.ms = none) (lt : t.ms = none) : wrapperEvents testWord s = wrapperEvents testWord t := by
  have observed (q : Cpu) (live : q.ms = none) :
      wrapperEvents testWord q =
        [(q.rip, testWord[0]!, [⟨false, q.regs.get .rcx,8⟩]), (q.rip+3#64,testWord[1]!,[])] := by
    simp [wrapperEvents,testWord,Crypto.P256.ModAdd.X86_64.dataAccesses,Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset, Size.bytes]
    change (step ⟨.bin .or .q (.reg .rax) (.mem (fromReg .rcx 0)),3⟩ q).rip = q.rip+3#64
    rw [step_or_reg_op (s := q) (len := 3) .q .rax false (.mem (fromReg .rcx 0)) (show Live q from live) rfl]
  rw [observed s ls,observed t lt,pc,address]

private theorem scan_words_public {s t : Cpu} (pc : s.rip = t.rip) (address : s.regs.get .rcx = t.regs.get .rcx)
    (ls : s.ms = none) (lt : t.ms = none) (n : Nat) :
    wrapperEvents (List.replicate n testWord).flatten s = wrapperEvents (List.replicate n testWord).flatten t := by
  induction n generalizing s t with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ,List.flatten_cons,wrapper_events_append,scan_word_public pc address ls lt]
    have x := fold_effect s ls
    have y := fold_effect t lt
    rw [ih (s := execute testWord s) (t := execute testWord t) (by rw [x,y,pc]) (by rw [x,y,Regs.get_set_same,Regs.get_set_same,address])
      (by rw [x]; exact ls) (by rw [y]; exact lt)]

private theorem zero_public {s t : Cpu} (pc : s.rip = t.rip) (address : s.regs.get .rbp = t.regs.get .rbp)
    (ls : s.ms = none) (lt : t.ms = none) : wrapperEvents zeroTest s = wrapperEvents zeroTest t := by
  have start (q : Cpu) (live : q.ms = none) :
      wrapperEvents scanInit q =
        [(q.rip,scanInit[0]!,[]),(q.rip+7#64,scanInit[1]!,[])] := by
    simp [wrapperEvents,scanInit,Crypto.P256.ModAdd.X86_64.dataAccesses,Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess,step, Cpu.stopped, Op.lockIllegal, live, Cpu.setReg, Cpu.setRip, fromReg]
  have x := scan_effect s ls
  have y := scan_effect t lt
  have endPC : (scanned s).rip = (scanned t).rip := by rw [x.pc,y.pc,pc]
  have words := scan_words_public
    (s := execute scanInit s) (t := execute scanInit t)
    (by rw [start_effect _ ls,start_effect _ lt,pc])
    (by rw [start_effect _ ls,start_effect _ lt]; simp [Regs.get_set_ne, Regs.get_set_same, address])
    (by rw [start_effect _ ls]; exact ls) (by rw [start_effect _ lt]; exact lt) 12
  rw [zero_split,wrapper_events_append,wrapper_events_append,
    show execute scanCode s = scanned s from rfl,show execute scanCode t = scanned t from rfl,
    show scanCode = scanInit ++ (List.replicate 12 testWord).flatten from rfl,
    wrapper_events_append,wrapper_events_append,start _ ls,start _ lt,pc,words]
  change _ ++ [((scanned s).rip,compare,[])] = _ ++ [((scanned t).rip,compare,[])]
  rw [endPC]

private theorem selected_word_events (i : Nat) (s : Cpu) (live : s.ms = none) :
    (
    let off : Nat := 8 * i
    let src := loadWord .r9 .rbp (BitVec.ofNat 64 off) (if off < 128 then 4 else 7)
    let prep := loadWord .rax .rsp (BitVec.ofNat 64 (96+off)) (if 96 + off < 128 then 5 else 8)
    let cmove : Instr := ⟨.cmov .e .q .rax (.reg .r9),4⟩
    let dst := saveWord .rbx (BitVec.ofNat 64 off) .rax (if off = 0 then 3 else if off < 128 then 4 else 7)
    let p := s.rip+BitVec.ofNat 64 prep.len
    let q := p+BitVec.ofNat 64 src.len
    wrapperEvents (selectWord i) s =
      [(s.rip,prep,[⟨false,s.regs.get .rsp+BitVec.ofNat 64 (96+off),8⟩]),
       (p,src,[⟨false,s.regs.get .rbp+BitVec.ofNat 64 off,8⟩]),
       (q,cmove,[]),(q+4#64,dst,[⟨true,s.regs.get .rbx+BitVec.ofNat 64 off,8⟩])]
    ) := by
  dsimp only
  let off : Nat := 8 * i
  let prep := loadWord .rax .rsp (BitVec.ofNat 64 (96+off)) (if 96 + off < 128 then 5 else 8)
  let src := loadWord .r9 .rbp (BitVec.ofNat 64 off) (if off < 128 then 4 else 7)
  let cmove : Instr := ⟨.cmov .e .q .rax (.reg .r9),4⟩
  let dst := saveWord .rbx (BitVec.ofNat 64 off) .rax (if off = 0 then 3 else if off < 128 then 4 else 7)
  change wrapperEvents [prep,src,cmove,dst] s = _
  let a := step prep s
  let b := step src a
  let c := step cmove b
  have x := load_word_effect s .rax .rsp (BitVec.ofNat 64 (96+off)) (if 96 + off < 128 then 5 else 8) live
  have y := load_word_effect a .r9 .rbp (BitVec.ofNat 64 off) (if off < 128 then 4 else 7)
    ((congrArg Cpu.ms x).trans live)
  have z := cmove_effect b ((congrArg Cpu.ms y).trans ((congrArg Cpu.ms x).trans live))
  have atA : a.rip = s.rip+BitVec.ofNat 64 prep.len := congrArg Cpu.rip x
  have atB : b.rip = a.rip+BitVec.ofNat 64 src.len := congrArg Cpu.rip y
  have atC : c.rip = b.rip+4#64 := congrArg Cpu.rip z
  have rbp : a.regs.get .rbp = s.regs.get .rbp := by
    change (step prep s).regs.get .rbp = _
    rw [x,Regs.get_set_ne _ _ _ _ (by decide)]
  have rbx : c.regs.get .rbx = s.regs.get .rbx := by
    change (step cmove b).regs.get .rbx = _
    rw [z,Regs.get_set_ne _ _ _ _ (by decide)]
    change (step src a).regs.get .rbx = _
    rw [y,Regs.get_set_ne _ _ _ _ (by decide)]
    change (step prep s).regs.get .rbx = _
    rw [x,Regs.get_set_ne _ _ _ _ (by decide)]
  change ([(s.rip,prep,[⟨false,(fromReg .rsp (BitVec.ofNat 64 (96+off))).addr s (s.rip+BitVec.ofNat 64 prep.len),8⟩]),
    (a.rip,src,[⟨false,(fromReg .rbp (BitVec.ofNat 64 off)).addr a (a.rip+BitVec.ofNat 64 src.len),8⟩]),
    (b.rip,cmove,[]),(c.rip,dst,[⟨true,(fromReg .rbx (BitVec.ofNat 64 off)).addr c (c.rip+BitVec.ofNat 64 dst.len),8⟩])] : List Event) = _
  rw [atC,atB,atA]
  simp [fromReg,Ea.addr,Ea.offset,rbp,rbx,off,src,dst,prep,cmove]

private theorem selection_public {base : Val} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    {s t : Cpu} (ptr : Pointers (layout a.cpu) s) (ptr' : Pointers (layout b.cpu) t)
    (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none)
    (n : Nat) (fits : n ≤ 36) : wrapperEvents (words n) s = wrapperEvents (words n) t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have x := select_all s ls (selection_slots a ptr) n (by omega)
    have y := select_all t lt (selection_slots b ptr') n (by omega)
    have nextPC : (execute (words n) s).rip = (execute (words n) t).rip := by rw [x.pc,y.pc,pc]
    have stack : (execute (words n) s).regs.get .rsp = (execute (words n) t).regs.get .rsp := by
      rw [x.work,y.work,ptr.workspace,ptr'.workspace,same.layout]
    have input : (execute (words n) s).regs.get .rbp = (execute (words n) t).regs.get .rbp := by
      rw [x.input,y.input,ptr.source,ptr'.source,same.layout]
    have output : (execute (words n) s).regs.get .rbx = (execute (words n) t).regs.get .rbx := by
      rw [x.output,y.output,ptr.destination,ptr'.destination,same.layout]
    rw [words_succ,wrapper_events_append,wrapper_events_append,ih (by omega),
      selected_word_events _ _ x.live,selected_word_events _ _ y.live,nextPC,stack,input,output]

private theorem release_public {s t : Cpu} (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    wrapperEvents release s = wrapperEvents release t := by
  rw [release_agrees, release_agrees]
  have rPC : (cleared s).rip = (cleared t).rip := congrArg (· + 2#64) pc
  have rSP : (cleared s).regs.get .rsp = (cleared t).regs.get .rsp := by
    simpa only [cleared, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp)] using sp
  have rest := caller_return_public 488#64 7 rPC rSP
    (show (cleared s).ms = none from ls) (show (cleared t).ms = none from lt)
  change (s.rip, zeroStatus, []) :: observations (returnCode 488#64 7) (step zeroStatus s) =
    (t.rip, zeroStatus, []) :: observations (returnCode 488#64 7) (step zeroStatus t)
  rw [clear_effect _ ls, clear_effect _ lt, rest, pc]

theorem transcript_public {base : Val} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    {allA allB : Cpu} {eventsA eventsB : List Event} (one : Transcript a allA eventsA) (two : Transcript b allB eventsB) :
    eventsA = eventsB := by
  obtain ⟨s,_,stepsA,atS,emittedA,_,rfl⟩ := one.phases
  obtain ⟨t,_,stepsB,atT,emittedB,_,rfl⟩ := two.phases
  obtain ⟨ptrA,liveA,pcA,_⟩ := tested_effect atS
  obtain ⟨ptrB,liveB,pcB,_⟩ := tested_effect atT
  have pc := atS.ready.pc.trans atT.ready.pc.symm
  have source : s.regs.get .rbp = t.regs.get .rbp := by rw [atS.ready.pointers.source,atT.ready.pointers.source,same.layout]
  have stack : (emitted s).regs.get .rsp = (emitted t).regs.get .rsp := by
    rw [emittedA.sp,emittedB.sp,same.layout]
  have leave := release_public (emittedA.pc.trans emittedB.pc.symm) stack emittedA.live emittedB.live
  rw [capture_public same a.live b.live, stages_public same stepsA stepsB,
    zero_public pc source atS.ready.live atT.ready.live,show select = words 36 from rfl,
    selection_public a b same ptrA ptrB (pcA.trans pcB.symm) liveA liveB 36 (by decide),leave]

end Crypto.BlsG2Double.X86_64
