import Proofs.Poly1305.RISCV64MacFinish

namespace Crypto.Poly1305.RISCV64

open Crypto.RISCV64 (CPU Reg Access)

structure MacTraceInput where
  start : Word
  stack : Word
  returnPC : Word
  key : Word
  metadata : Word
  output : Word
  offset : Nat
  count : Nat
  deriving DecidableEq

def MacInvocation.traceInput {base : Word} (call : MacInvocation base) : MacTraceInput :=
  ⟨routineAddress base .authenticate, call.cpu.reg 2#5, call.cpu.reg 1#5,
    (macKeyRegion call.cpu).base, (macMessageRegion call.cpu call.message).base, (macTagRegion call.cpu).base,
    call.message.offset, call.message.bytes.size⟩

def MacTraceInput.workspace (p : MacTraceInput) : Word := p.stack - 208#64
def MacTraceInput.payload (p : MacTraceInput) : Word := p.metadata + BitVec.ofNat 64 p.offset
def MacTraceInput.tailBytes (p : MacTraceInput) : Nat := p.count % 16

/-- Concrete public registers needed to compare one decoded fragment. -/
def SameTraceValues (regs : List Reg) (a b : CPU) : Prop :=
  ∀ r ∈ regs, a.reg r = b.reg r

private theorem public_two {s t : CPU} {a b : Reg}
    (pc : s.pc = t.pc) (first : s.reg a = t.reg a) (second : s.reg b = t.reg b) :
    PublicFlow [a, b] s t := by
  refine ⟨pc, ?_⟩
  intro r used
  simp only [List.mem_cons, List.not_mem_nil, or_false] at used
  rcases used with rfl | rfl
  · exact first
  · exact second

theorem mac_enter_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    observations (callerEnter 96) s = observations (callerEnter 96) t := by
  have ready : PublicFlow [2#5] s t := ⟨pc, fun r member => by
    have eq : r = 2#5 := by simpa using member
    rw [eq]
    exact sp⟩
  exact (flow_fragment (ops := callerEnter 96) (after := []) (by decide +kernel) ready).1

theorem mac_header_public {s t : CPU} (pc : s.pc = t.pc) (pointer : s.reg 11#5 = t.reg 11#5) :
    observations macHeader s = observations macHeader t := by
  have ready : PublicFlow [11#5] s t := ⟨pc, fun r member => by
    have eq : r = 11#5 := by simpa using member
    rw [eq]
    exact pointer⟩
  exact (flow_fragment (ops := macHeader) (after := []) (by decide +kernel) ready).1

theorem mac_full_args_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    observations macFullArgs s = observations macFullArgs t := by
  have ready : PublicFlow [2#5] s t := ⟨pc, fun r member => by
    have eq : r = 2#5 := by simpa using member
    rw [eq]
    exact sp⟩
  exact (flow_fragment (ops := macFullArgs) (after := []) (by decide +kernel) ready).1

theorem mac_tail_guard_public {s t : CPU} (pc : s.pc = t.pc) :
    observations macTailGuard s = observations macTailGuard t := by
  change [Access.fetch s.pc 4] :: [Access.fetch (s.pc + 4#64) 4] :: [] =
    [Access.fetch t.pc 4] :: [Access.fetch (t.pc + 4#64) 4] :: []
  rw [pc]

theorem mac_tail_setup_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    observations macTailSetup s = observations macTailSetup t := by
  have ready : PublicFlow [2#5] s t := ⟨pc, fun r member => by
    have eq : r = 2#5 := by simpa using member
    rw [eq]
    exact sp⟩
  exact (flow_fragment (ops := macTailSetup) (after := []) (by decide +kernel) ready).1

def macCopyPublic : List Reg := [2#5, 6#5, 7#5, 21#5]

theorem mac_copy_public {s t : CPU} (count : Nat) (inputs : PublicFlow macCopyPublic s t) :
    observations (macTailCopies count) s = observations (macTailCopies count) t ∧
      PublicFlow macCopyPublic (execute (macTailCopies count) s) (execute (macTailCopies count) t) := by
  induction count with
  | zero => exact ⟨rfl, inputs⟩
  | succ n ih =>
    have one : TraceFlow macTailCopy (execute (macTailCopies n) s) (execute (macTailCopies n) t) macCopyPublic :=
      flow_fragment (by decide +kernel) ih.2
    have composed : TraceFlow (macTailCopies n ++ macTailCopy) s t macCopyPublic := (show TraceFlow _ _ _ _ from ih).append one
    exact composed

theorem mac_tail_args_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5)
    (count : s.reg 21#5 = t.reg 21#5) :
    observations macTailArgs s = observations macTailArgs t := by
  exact (flow_fragment (ops := macTailArgs) (after := []) (by decide +kernel) (public_two pc sp count)).1

theorem mac_emit_args_public {s t : CPU} (pc : s.pc = t.pc) :
    observations macEmitArgs s = observations macEmitArgs t := by
  exact (flow_fragment (ops := macEmitArgs) (before := []) (after := []) (by decide +kernel) ⟨pc, by simp⟩).1

theorem mac_success_public {s t : CPU} (pc : s.pc = t.pc) :
    observations macSuccess s = observations macSuccess t := by
  exact (flow_fragment (ops := macSuccess) (before := []) (after := []) (by decide +kernel) ⟨pc, by simp⟩).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3800000 in
theorem mac_leave_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    observations (callerLeave 96) s = observations (callerLeave 96) t := by
  let before := (callerLeave 96).dropLast
  let ret := scalar .ret 2
  have code : callerLeave 96 = before ++ [ret] := by decide +kernel
  have ready : PublicFlow [2#5] s t := ⟨pc, fun r member => by
    have eq : r = 2#5 := by simpa using member
    rw [eq]
    exact sp⟩
  have part := flow_fragment (ops := before) (after := []) (by decide +kernel) ready
  have last (u : CPU) : observations [ret] u = [[Access.fetch u.pc 2]] := rfl
  rw [code, observations_append, observations_append, part.1, last, last, part.2.pc]

def SameMacPublic {base : Word} (a b : MacInvocation base) : Prop :=
  a.traceInput = b.traceInput

theorem SameMacPublic.stack {base a b} (same : @SameMacPublic base a b) :
    a.cpu.reg 2#5 = b.cpu.reg 2#5 := congrArg MacTraceInput.stack same

theorem SameMacPublic.workspace {base a b} (same : @SameMacPublic base a b) :
    macWorkspace a.cpu = macWorkspace b.cpu := congrArg MacTraceInput.workspace same

theorem SameMacPublic.payload {base a b} (same : @SameMacPublic base a b) :
    (macPayloadRegion a.cpu a.message).base = (macPayloadRegion b.cpu b.message).base :=
  congrArg MacTraceInput.payload same

theorem SameMacPublic.count {base a b} (same : @SameMacPublic base a b) :
    a.message.bytes.size = b.message.bytes.size := congrArg MacTraceInput.count same

theorem SameMacPublic.remainder {base a b} (same : @SameMacPublic base a b) :
    (macRemainder a).size = (macRemainder b).size := by
  rw [mac_remainder_size a, mac_remainder_size b, same.count]

theorem call_observation {label : CallLabel} {s t : CPU} (pc : s.pc = t.pc) :
    (callInstruction label).accesses s = (callInstruction label).accesses t := by
  change [Access.fetch s.pc 4] = [Access.fetch t.pc 4]
  rw [pc]

theorem Replay.execution {bytes : List (Array UInt8)} {base : Word} {s out : CPU}
    {ops : List Op} {events : List (List Access)} (proof : Replay bytes base s ops events out) :
    out = execute ops s := by
  induction proof with
  | nil => rfl
  | step _ _ _ ih => exact ih

theorem start_public {base a b} (same : @SameMacPublic base a b) :
    callerStartEvents a.cpu = callerStartEvents b.cpu := by
  have pcs := a.pc.trans b.pc.symm
  obtain ⟨pca, ra⟩ := caller_start_values a.cpu
  obtain ⟨pcb, rb⟩ := caller_start_values b.cpu
  rw [callerStartEvents, callerStartEvents, mac_enter_public pcs same.stack]
  rw [mac_header_public (pca.trans ((congrArg (· + 28#64) pcs).trans pcb.symm))
    (ra.trans ((congrArg MacTraceInput.metadata same).trans rb.symm))]

theorem MacInitTrace.public {base a b left right} (same : @SameMacPublic base a b)
    (u : MacInitTrace a left) (v : MacInitTrace b right) : left = right := by
  obtain ⟨s, first, outS, hS, replayS, obsS⟩ := u.trace
  obtain ⟨t, last, outT, hT, replayT, obsT⟩ := v.trace
  have args : SameInitAddresses (enteredCall base .macInit s) (enteredCall base .macInit t) := by
    refine ⟨rfl, (enteredCall_link _ _ _).trans (enteredCall_link _ _ _).symm, ?_, ?_, ?_⟩
    · rw [enteredCall_reg _ _ _ _ (by decide), enteredCall_reg _ _ _ _ (by decide), hS.stack, hT.stack]
      exact same.workspace
    · change (enteredCall base .macInit s).reg 11#5 = (enteredCall base .macInit t).reg 11#5
      rw [enteredCall_reg _ _ _ _ (by decide), enteredCall_reg _ _ _ _ (by decide), hS.state, hT.state]
      exact same.workspace
    · change (enteredCall base .macInit s).reg 10#5 = (enteredCall base .macInit t).reg 10#5
      rw [enteredCall_reg _ _ _ _ (by decide), enteredCall_reg _ _ _ _ (by decide), hS.key, hT.key]
      exact congrArg MacTraceInput.key same
  rw [obsS, obsT, start_public same, call_observation (hS.pc.trans hT.pc.symm), init_public_trace replayS replayT args]

private theorem blocks_call_public {base : Word} {label : CallLabel} {s t outS outT : CPU} {left right : List (List Access)} {padA padB : Bool}
    (entryA : BlocksEntry (enteredCall base label s) padA) (entryB : BlocksEntry (enteredCall base label t) padB)
    (a : BlocksReplay (routineAddress base .absorb) (enteredCall base label s)
      (blocksPath (blocksInputCount (enteredCall base label s))) left outS)
    (b : BlocksReplay (routineAddress base .absorb) (enteredCall base label t)
      (blocksPath (blocksInputCount (enteredCall base label t))) right outT)
    (frame : s.reg 2#5 = t.reg 2#5)
    (state : (enteredCall base label s).reg 10#5 = (enteredCall base label t).reg 10#5)
    (source : (enteredCall base label s).reg 11#5 = (enteredCall base label t).reg 11#5)
    (control : (enteredCall base label s).reg 12#5 = (enteredCall base label t).reg 12#5)
    (count : blocksCountWord (enteredCall base label s) = blocksCountWord (enteredCall base label t)) :
    left = right := by
  have stack : (enteredCall base label s).reg 2#5 = (enteredCall base label t).reg 2#5 := by
    rw [enteredCall_reg _ _ _ _ (by decide), enteredCall_reg _ _ _ _ (by decide), frame]
  have ret : (enteredCall base label s).reg 1#5 = (enteredCall base label t).reg 1#5 :=
    (enteredCall_link _ _ _).trans (enteredCall_link _ _ _).symm
  have checked := blockPublic_entry (enteredCall base label s) (enteredCall base label t) rfl stack state source control ret
  exact blocks_public entryA entryB checked count (a.execution ▸ a) (b.execution ▸ b)

theorem MacFullTrace.public {base a b left right} (same : @SameMacPublic base a b)
    (u : MacFullTrace a left) (v : MacFullTrace b right) : left = right := by
  obtain ⟨s, priorS, traceS, outS, hS, initS, a0, a1, a2, aCount, pcS, entryS, replayS, obsS⟩ := u.trace
  obtain ⟨t, priorT, traceT, outT, hT, initT, b0, b1, b2, bCount, pcT, entryT, replayT, obsT⟩ := v.trace
  have stack : (execute macFullArgs s).reg 2#5 = (execute macFullArgs t).reg 2#5 := by
    rw [(mac_full_args_effect s).2.2.1, (mac_full_args_effect t).2.2.1, hS.stack, hT.stack]
    exact same.workspace
  have state := a0.trans (same.workspace.trans b0.symm)
  have source := a1.trans (same.payload.trans b1.symm)
  have control := a2.trans ((congrArg (· + 80#64) same.workspace).trans b2.symm)
  have count := aCount.trans ((congrArg (fun n => BitVec.ofNat 64 (macFullLength n)) same.count).trans bCount.symm)
  have obs := blocks_call_public entryS entryT replayS replayT stack state source control count
  rw [obsS, obsT, initS.public same initT, mac_full_args_public (hS.pc.trans hT.pc.symm)
    (hS.stack.trans (same.workspace.trans hT.stack.symm)),
    call_observation (pcS.trans pcT.symm), obs]

theorem MacTailPrepTrace.public {base a b s t left right} (same : @SameMacPublic base a b)
    (fullS : MacFullResult base a s) (fullT : MacFullResult base b t)
    (u : MacTailPrepTrace a s left) (v : MacTailPrepTrace b t right) : left = right := by
  obtain ⟨gS, gSP, pcS, spS, idxS, numS, srcS, obsS⟩ := u.trace
  obtain ⟨gT, gTP, pcT, spT, idxT, numT, srcT, obsT⟩ := v.trace
  let afterS := execute macTailSetup (execute macTailGuard s)
  let afterT := execute macTailSetup (execute macTailGuard t)
  have fromS : afterS.reg 6#5 = afterT.reg 6#5 := by
    change macTailSource afterS = macTailSource afterT
    rw [srcS, srcT, same.payload, same.count]
  have sizes := numS.trans ((congrArg (BitVec.ofNat 64) same.remainder).trans numT.symm)
  have start : PublicFlow macCopyPublic afterS afterT := by
    refine ⟨pcS.trans pcT.symm, ?_⟩
    intro r member
    simp only [macCopyPublic, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact spS.trans (same.workspace.trans spT.symm)
    · exact fromS
    · exact idxS.trans idxT.symm
    · exact sizes
  have copies := mac_copy_public (macRemainder a).size start
  have finish := mac_tail_args_public copies.2.pc (copies.2.regs 2#5 (by simp [macCopyPublic]))
    (copies.2.regs 21#5 (by simp [macCopyPublic]))
  rw [obsS, obsT, mac_tail_guard_public (fullS.pc.trans fullT.pc.symm),
    mac_tail_setup_public (gS.trans gT.symm) (gSP.trans (same.workspace.trans gTP.symm)),
    ← same.remainder, copies.1, finish]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6500000 in
theorem MacTailCallTrace.public {base a b s t fullS fullT left right} (same : @SameMacPublic base a b)
    (setupS : MacTailSetup base a fullS s) (setupT : MacTailSetup base b fullT t)
    (u : MacTailCallTrace a s left) (v : MacTailCallTrace b t right) : left = right := by
  obtain ⟨outS, entryS, replayS, obsS⟩ := u.trace
  obtain ⟨outT, entryT, replayT, obsT⟩ := v.trace
  have state : (enteredCall base .macTail s).reg 10#5 = (enteredCall base .macTail t).reg 10#5 := by
    rw [enteredCall_reg _ _ _ _ (by decide), enteredCall_reg _ _ _ _ (by decide), setupS.stateArg, setupT.stateArg]
    exact same.workspace
  have src : (enteredCall base .macTail s).reg 11#5 = (enteredCall base .macTail t).reg 11#5 := by
    rw [enteredCall_reg _ _ _ _ (by decide), enteredCall_reg _ _ _ _ (by decide), setupS.sourceArg, setupT.sourceArg]
    exact congrArg (· + 64#64) same.workspace
  have sz : (enteredCall base .macTail s).reg 12#5 = (enteredCall base .macTail t).reg 12#5 := by
    rw [enteredCall_reg _ _ _ _ (by decide), enteredCall_reg _ _ _ _ (by decide), setupS.controlArg, setupT.controlArg]
    exact congrArg (· + 80#64) same.workspace
  have counts : blocksCountWord (enteredCall base .macTail s) = blocksCountWord (enteredCall base .macTail t) := by
    unfold blocksCountWord
    rw [enteredCall_reg _ _ _ _ (by decide), enteredCall_reg _ _ _ _ (by decide)]
    exact setupS.countWord.trans setupT.countWord.symm
  have obs := blocks_call_public entryS entryT replayS replayT
    (setupS.stack.trans (same.workspace.trans setupT.stack.symm)) state src sz counts
  exact obsS.trans ((congrArg₂ List.cons (call_observation (setupS.pc.trans setupT.pc.symm)) obs).trans obsT.symm)

theorem MacAbsorbedTrace.public {base a b left right} (same : @SameMacPublic base a b)
    (u : MacAbsorbedTrace a left) (v : MacAbsorbedTrace b right) : left = right := by
  cases u with
  | allFull finish front empty =>
    cases v with
    | allFull other next _ =>
      rw [front.public same next, mac_tail_guard_public (finish.pc.trans other.pc.symm)]
    | shortTail _ _ _ _ _ nonzero =>
      have := same.remainder
      omega
  | shortTail full front tail setup body nonzero =>
    cases v with
    | allFull _ _ empty =>
      have := same.remainder
      omega
    | shortTail other next ready staged last _ =>
      rw [front.public same next, setup.public same full other staged, body.public same tail ready last]

theorem MacEmitTrace.public {base a b left right} (same : @SameMacPublic base a b)
    (u : MacEmitTrace a left) (v : MacEmitTrace b right) : left = right := by
  obtain ⟨s, priorS, lastS, outS, hS, firstS, a0, a1, pcS, replayS, obsS⟩ := u.trace
  obtain ⟨t, priorT, lastT, outT, hT, firstT, b0, b1, pcT, replayT, obsT⟩ := v.trace
  have stack : (enteredCall base .macEmit (execute macEmitArgs s)).reg 2#5 =
      (enteredCall base .macEmit (execute macEmitArgs t)).reg 2#5 := by
    rw [enteredCall_reg _ _ _ _ (by decide), enteredCall_reg _ _ _ _ (by decide),
      (mac_emit_args_effect s).2.2.1, (mac_emit_args_effect t).2.2.1, hS.sp, hT.sp]
    exact same.workspace
  have link : (enteredCall base .macEmit (execute macEmitArgs s)).reg 1#5 =
      (enteredCall base .macEmit (execute macEmitArgs t)).reg 1#5 :=
    (enteredCall_link _ _ _).trans (enteredCall_link _ _ _).symm
  have args : SameLeafAddresses emitImage (enteredCall base .macEmit (execute macEmitArgs s))
      (enteredCall base .macEmit (execute macEmitArgs t)) :=
    ⟨rfl, link, stack, a1.trans ((congrArg MacTraceInput.output same).trans b1.symm), a0.trans (same.workspace.trans b0.symm)⟩
  have eq := emit_public_trace replayS replayT args
  rw [obsS, obsT, firstS.public same firstT, mac_emit_args_public (hS.pc.trans hT.pc.symm),
    call_observation (pcS.trans pcT.symm), eq]

theorem MacTrace.public {base a b left right} (same : @SameMacPublic base a b)
    (u : MacTrace a left) (v : MacTrace b right) : left = right := by
  obtain ⟨s, priorS, hS, firstS, pcS, spS, obsS⟩ := u.trace
  obtain ⟨t, priorT, hT, firstT, pcT, spT, obsT⟩ := v.trace
  rw [obsS, obsT, firstS.public same firstT, mac_success_public (hS.pc.trans hT.pc.symm),
    mac_leave_public (pcS.trans pcT.symm) (spS.trans (same.workspace.trans spT.symm))]

end Crypto.Poly1305.RISCV64
