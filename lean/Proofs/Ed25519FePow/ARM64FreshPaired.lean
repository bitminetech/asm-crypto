import Proofs.Ed25519FePow.ARM64FreshAmbient
import Proofs.Ed25519FePow.ARM64ProbeTrace
import Proofs.Ed25519FeMul.ARM64Public
import Proofs.Ed25519PublicKey.ARM64CallerSaveTrace

namespace Crypto.Ed25519.FePow.ARM64

open Arm64
open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded)
open Crypto.ARM64.Linked (LinkedExecution replay_linked Operation PureOperation)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public decoded_register_frame)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Ed25519.PublicKey.ARM64 (linkedBranch_effect callerEnter_tracePublic)
open Crypto.X25519.Invert.ARM64 (variableShift)
open Crypto.Poly1305.ARM64 (Replay localInstruction)

def Paired (base : Word) (s t u v : State) :=
  ∃ events, LinkedExecution (imageAt base) s events u ∧ LinkedExecution (imageAt base) t events v

theorem Paired.paths {base : Word} {s t u v : State} (ran : Paired base s t u v) :
    Path base s u ∧ Path base t v := by
  obtain ⟨_, left, right⟩ := ran
  exact ⟨⟨_, left⟩, ⟨_, right⟩⟩

theorem Paired.trans {base : Word} {s t u v w x : State} (first : Paired base s t u v)
    (last : Paired base u v w x) : Paired base s t w x := by
  obtain ⟨_, one, two⟩ := first
  obtain ⟨_, three, four⟩ := last
  exact ⟨_, one.append three, two.append four⟩

private theorem paired_local {base : Word} {routine : Routine} {s t u v : State}
    {code : List Instr} {ea eb : List InstructionObservation}
    (left : Replay (imageAt base routine) s code ea u)
    (right : Replay (imageAt base routine) t code eb v)
    (allowed : code.all localInstruction = true) (same : ea = eb) : Paired base s t u v :=
  ⟨ea, replay_linked (imageAt := imageAt base) (routine := routine) left allowed,
    same.symm ▸ replay_linked (imageAt := imageAt base) (routine := routine) right allowed⟩

private theorem paired_operation {base : Word} {s t u v : State} {op : Instr}
    {a b : List InstructionObservation}
    (left : Replay (powerProgram base) s [op] a u)
    (right : Replay (powerProgram base) t [op] b v)
    (allowed : Operation op) (same : a = b) : Paired base s t u v := by
  have allowedOps : ∀ i ∈ ([op] : List Instr), Operation i := by
    intro i hit
    rwa [List.mem_singleton.mp hit]
  exact ⟨a, replay_operations left allowedOps, same.symm ▸ replay_operations right allowedOps⟩

private theorem mul_site_pc (square : Bool) (s : State) :
    (mulSite square s).pc = s.pc + 4#64 + 4#64 + 4#64 := by cases square <;> rfl

private theorem mul_site_sp (square : Bool) (s : State) :
    (mulSite square s).sp = s.sp := by cases square <;> rfl

private theorem args_public (square : Bool) {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents (mulArgs square) s = decodedEvents (mulArgs square) t := by
  cases square <;>
    change ([⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩,
      ⟨s.pc + 4#64, s.pc + 4#64 + 4#64, s.sp, s.sp, []⟩,
      ⟨s.pc + 4#64 + 4#64, s.pc + 4#64 + 4#64 + 4#64, s.sp, s.sp, []⟩] : List InstructionObservation) =
      [⟨t.pc, t.pc + 4#64, t.sp, t.sp, []⟩,
       ⟨t.pc + 4#64, t.pc + 4#64 + 4#64, t.sp, t.sp, []⟩,
       ⟨t.pc + 4#64 + 4#64, t.pc + 4#64 + 4#64 + 4#64, t.sp, t.sp, []⟩] <;> rw [pc, sp]

theorem child_public {base : Word} (square : Bool) (s t : State)
    (sPC : s.pc = base + BitVec.ofNat 64 (mulArgPC square))
    (tPC : t.pc = base + BitVec.ofNat 64 (mulArgPC square))
    (sp : s.sp = t.sp) (sLive : s.status = .Running) (tLive : t.status = .Running)
    (sText : (powerProgram base).CodeLoaded s.mem) (tText : (powerProgram base).CodeLoaded t.mem)
    (sChild : (imageAt base .multiplier).CodeLoaded s.mem) (tChild : (imageAt base .multiplier).CodeLoaded t.mem)
    (left : MulGrants square s) (right : MulGrants square t) :
    Paired base s t (mulOutput square s) (mulOutput square t) := by
  obtain ⟨⟨_, setupS⟩, callS, ⟨_, childS⟩, _⟩ :=
    mulOutput_replays square base s sPC sLive sText sChild left
  obtain ⟨⟨_, setupT⟩, callT, ⟨_, childT⟩, _⟩ :=
    mulOutput_replays square base t tPC tLive tText tChild right
  have pc := sPC.trans tPC.symm
  have frontForms : (mulArgs square).all localInstruction = true := by cases square <;> decide +kernel
  have frontPublic := setupS.decoded_events.trans ((args_public square pc sp).trans setupT.decoded_events.symm)
  have front := paired_local (routine := .wrapper) setupS setupT frontForms frontPublic
  have sitePC : (mulSite square s).pc = (mulSite square t).pc := by rw [mul_site_pc, mul_site_pc, pc]
  have siteSP : (mulSite square s).sp = (mulSite square t).sp := by rw [mul_site_sp, mul_site_sp, sp]
  have callObs : instructionObservation (.bl (mulDisp square)) (mulSite square s) =
      instructionObservation (.bl (mulDisp square)) (mulSite square t) := by
    let d := mulDisp square
    let x := mulSite square s
    let y := mulSite square t
    change (⟨x.pc, x.pc + d, x.sp, x.sp, []⟩ : InstructionObservation) = ⟨y.pc, y.pc + d, y.sp, y.sp, []⟩
    rw [show x.pc = y.pc from sitePC, show x.sp = y.sp from siteSP]
  have branch := paired_operation callS callT (.call (mulDisp square)) (congrArg (fun x => [x]) callObs)
  have effectS := linkedBranch_effect (mulSite square s) (mulDisp square)
  have effectT := linkedBranch_effect (mulSite square t) (mulDisp square)
  have argsS := mulEntry_args square s
  have argsT := mulEntry_args square t
  have same : PublicRegisters Crypto.Ed25519.FeMul.ARM64.initialArgs (mulEntry square s) (mulEntry square t) := by
    refine ⟨effectS.target.trans ((congrArg (· + mulDisp square) sitePC).trans effectT.target.symm),
      argsS.stack.trans (sp.trans argsT.stack.symm), ?_⟩
    intro r present
    simp only [Crypto.Ed25519.FeMul.ARM64.initialArgs, List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl | rfl | rfl
    · exact argsS.left.trans ((congrArg (· + leftOffset square) sp).trans argsT.left.symm)
    · exact argsS.right.trans ((congrArg (· + rightOffset square) sp).trans argsT.right.symm)
    · exact argsS.result.trans ((congrArg (· + resultOffset square) sp).trans argsT.result.symm)
    · exact effectS.link.trans ((congrArg (· + 4#64) sitePC).trans effectT.link.symm)
  have child := paired_local (routine := .multiplier) childS childT (by decide +kernel)
    (Crypto.Ed25519.FeMul.ARM64.public_trace childS childT same)
  exact front.trans (branch.trans child)

set_option maxRecDepth 8192 in
theorem probe_trace {base : Word} {s : State} (probe : PowerProbeExecution base s) :
    LinkedExecution (imageAt base) s (decodedEvents powerProbe s) (powerChosen s) := by
  obtain ⟨_, load⟩ := probe.load
  have first := replay_linked (imageAt := imageAt base) (routine := Routine.wrapper) load (by decide +kernel)
  have middle := replay_operations probe.shift (fun i h =>
    (List.mem_singleton.mp h).symm ▸ .pure (PureOperation.variableShiftRight64 .x9 .x9 .x20))
  have last := replay_operations probe.branch (fun i h =>
    (List.mem_singleton.mp h).symm ▸ .pure (PureOperation.testBit .W32 false .x9 0 24#64))
  have exactTrace := ((load.append probe.shift).append probe.branch).decoded_events
  have shape : (powerProbeLoad ++ [variableShift]) ++ [skipProduct] = powerProbe := rfl
  rw [shape] at exactTrace
  rw [← exactTrace, List.append_assoc]
  exact first.append (middle.append last)

private theorem copy_paired {base : Word} {s t : State} (a : CopyAccess s) (b : CopyAccess t)
    (pcS : s.pc = base + 124#64) (pcT : t.pc = base + 124#64) (sp : s.sp = t.sp)
    (textS : (powerProgram base).CodeLoaded s.mem) (textT : (powerProgram base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running) : Paired base s t (squareCopy s) (squareCopy t) := by
  obtain ⟨_, first⟩ := squareCopy_replays base s a pcS textS liveS
  obtain ⟨_, last⟩ := squareCopy_replays base t b pcT textT liveT
  have same : PublicRegisters [] s t := ⟨pcS.trans pcT.symm, sp, by simp⟩
  have sharedTrace := (replay_public first last same (by intro impossible; cases impossible) (by decide +kernel)).1
  exact paired_local (routine := .wrapper) first last (by decide +kernel) sharedTrace

private theorem join_paired {base : Word} {s t : State}
    (pcS : s.pc = base + 120#64) (pcT : t.pc = base + 120#64) (sp : s.sp = t.sp)
    (textS : (powerProgram base).CodeLoaded s.mem) (textT : (powerProgram base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running) :
    Paired base s t (runDecoded [.b 20#64] s) (runDecoded [.b 20#64] t) := by
  have traceS := product_join_trace base s pcS textS liveS
  have traceT := product_join_trace base t pcT textT liveT
  have same : instructionObservation (.b 20#64) s = instructionObservation (.b 20#64) t := by
    change (⟨s.pc, s.pc + 20#64, s.sp, s.sp, []⟩ : InstructionObservation) =
      ⟨t.pc, t.pc + 20#64, t.sp, t.sp, []⟩
    rw [pcS, pcT, sp]
  rw [← same] at traceT
  exact ⟨_, traceS, traceT⟩

theorem round_public {base : Word} {a b : Call base} {s t : State} {i : Fin 255} {e : Nat}
    (left : RoundSetup a s i e) (right : RoundSetup b t i e)
    (sp : s.sp = t.sp) (exponentPointer : s.readReg64 .x21 = t.readReg64 .x21) :
    Paired base s t (round base s) (round base t) := by
  obtain ⟨readyS, _⟩ := round_ready left
  obtain ⟨readyT, _⟩ := round_ready right
  have square := child_public true s t left.site right.site sp left.live right.live left.text right.text
    left.child right.child readyS.square readyT.square
  obtain ⟨squareS, squareT⟩ := square.paths
  have probeS := probe_trace (powerProbe_replays base _ i e readyS.bit readyS.squareReturn
    (squareS.code left.text) squareS.running)
  have probeT := probe_trace (powerProbe_replays base _ i e readyT.bit readyT.squareReturn
    (squareT.code right.text) squareT.running)
  have probeSP : (mulOutput true s).sp = (mulOutput true t).sp :=
    (mulOutput_exact readyS.square).2.1.trans (sp.trans (mulOutput_exact readyT.square).2.1.symm)
  have probePtr : (mulOutput true s).readReg64 .x21 = (mulOutput true t).readReg64 .x21 :=
    (mulOutput_keeps_saved true s 2).trans (exponentPointer.trans (mulOutput_keeps_saved true t 2).symm)
  have probePublic := probe_public i e readyS.bit readyT.bit (readyS.squareReturn.trans readyT.squareReturn.symm)
    probeSP probePtr
  have probe : Paired base (mulOutput true s) (mulOutput true t) (afterProbe s) (afterProbe t) :=
    ⟨_, probeS, probePublic.symm ▸ probeT⟩
  have throughProbe := square.trans probe
  obtain ⟨pS, pT⟩ := throughProbe.paths
  have chosenSP : (afterProbe s).sp = (afterProbe t).sp :=
    (probe_stack _).trans (probeSP.trans (probe_stack _).symm)
  have site (u : State) (ready : RoundValues base u i e) :
      (afterProbe u).pc = base + (if e.testBit i.val then 104#64 else 124#64) := by
    rw [show (afterProbe u).pc = _ from (power_chosen _ i e ready.bit).1, ready.squareReturn]
    cases e.testBit i.val <;> simp [BitVec.add_assoc]
  have selection : Paired base (afterProbe s) (afterProbe t) (joined base s) (joined base t) := by
    cases hit : e.testBit i.val
    · have atS : (afterProbe s).pc = base + 124#64 := by simpa only [hit, Bool.false_eq_true, if_false] using site s readyS
      have atT : (afterProbe t).pc = base + 124#64 := by simpa only [hit, Bool.false_eq_true, if_false] using site t readyT
      have skipS : (afterProbe s).pc ≠ base + 104#64 := by rw [atS]; simp
      have skipT : (afterProbe t).pc ≠ base + 104#64 := by rw [atT]; simp
      rw [joined, if_neg skipS, joined, if_neg skipT]
      exact copy_paired (readyS.copy hit) (readyT.copy hit) atS atT chosenSP
        (pS.code left.text) (pT.code right.text) pS.running pT.running
    · have atS : (afterProbe s).pc = base + 104#64 := by simpa only [hit, if_true] using site s readyS
      have atT : (afterProbe t).pc = base + 104#64 := by simpa only [hit, if_true] using site t readyT
      rw [joined, if_pos atS, joined, if_pos atT]
      have run := child_public false _ _ atS atT chosenSP pS.running pT.running
        (pS.code left.text) (pT.code right.text) (pS.code left.child) (pT.code right.child)
        (readyS.product hit) (readyT.product hit)
      have retS := (child_path false base _ atS pS.running (pS.code left.text) (pS.code left.child)
        (readyS.product hit)).2
      have retT := (child_path false base _ atT pT.running (pT.code right.text) (pT.code right.child)
        (readyT.product hit)).2
      obtain ⟨qS, qT⟩ := run.paths
      have rsp := (mulOutput_exact (readyS.product hit)).2.1.trans
        (chosenSP.trans (mulOutput_exact (readyT.product hit)).2.1.symm)
      exact run.trans (join_paired retS retT rsp (qS.code (pS.code left.text)) (qT.code (pT.code right.text))
        qS.running qT.running)
  have throughJoin := throughProbe.trans selection
  obtain ⟨jS, jT⟩ := throughJoin.paths
  have latchS := (round_joined readyS left.site left.live left.text left.child).2
  have latchT := (round_joined readyT right.site right.live right.text right.child).2
  have indexS := (joined_keeps_saved base s 1).trans left.counter
  have indexT := (joined_keeps_saved base t 1).trans right.counter
  have activeS := (round_path readyS left.site left.live left.text left.child).running
  have activeT := (round_path readyT right.site right.live right.text right.child).running
  have rsp := (joined_stack readyS).trans (sp.trans (joined_stack readyT).symm)
  have walkS := powerLatch_replaysPublic i indexS latchS (jS.code left.text) activeS
  have walkT := powerLatch_replaysPublic i indexT latchT (jT.code right.text) activeT
  have same := congrArg₂ (fun pc sp => powerLatchEvents pc sp i) (latchS.trans latchT.symm) rsp
  exact throughJoin.trans (paired_local (routine := .wrapper) walkS walkT (by decide +kernel) same)

structure SamePublic {base : Word} (c d : Call base) : Prop where
  stack : c.cpu.sp = d.cpu.sp
  source : (inputArea c.cpu).base = (inputArea d.cpu).base
  expAddress : (exponentArea c.cpu).base = (exponentArea d.cpu).base
  expBytes : exponent c.cpu = exponent d.cpu
  destination : (outputArea c.cpu).base = (outputArea d.cpu).base
  link : c.cpu.readReg64 .lr = d.cpu.readReg64 .lr

private theorem local_fragment {base : Word} {s t : State} {off : Nat} {code : List Instr}
    (check : Crypto.Poly1305.ARM64.checkStraightLine powerProgram off code = true)
    (siteS : s.pc = base + BitVec.ofNat 64 off) (siteT : t.pc = base + BitVec.ofNat 64 off)
    (textS : (powerProgram base).CodeLoaded s.mem) (textT : (powerProgram base).CodeLoaded t.mem)
    (liveS : (runDecoded code s).status = .Running) (liveT : (runDecoded code t).status = .Running)
    (sharedTrace : decodedEvents code s = decodedEvents code t) :
    Paired base s t (runDecoded code s) (runDecoded code t) := by
  obtain ⟨_, a⟩ := Crypto.Poly1305.ARM64.fragment_replay check siteS textS liveS
  obtain ⟨_, b⟩ := Crypto.Poly1305.ARM64.fragment_replay check siteT textT liveT
  exact paired_local (routine := .wrapper) a b (Crypto.Poly1305.ARM64.checkStraightLine_permitted check)
    (a.decoded_events.trans (sharedTrace.trans b.decoded_events.symm))

private theorem checked_public_fragment {base : Word} {s t : State} {off : Nat}
    {code : List Instr} {known : List (BitVec 5)}
    (check : Crypto.Poly1305.ARM64.checkStraightLine powerProgram off code = true)
    (siteS : s.pc = base + BitVec.ofNat 64 off) (siteT : t.pc = base + BitVec.ofNat 64 off)
    (textS : (powerProgram base).CodeLoaded s.mem) (textT : (powerProgram base).CodeLoaded t.mem)
    (liveS : (runDecoded code s).status = .Running) (liveT : (runDecoded code t).status = .Running)
    (same : PublicRegisters known s t)
    (flags : Crypto.AES128CTR.ARM64.needsFlags code = false)
    (checked : Crypto.AES128CTR.ARM64.checkPublicFragment known code = true) :
    Paired base s t (runDecoded code s) (runDecoded code t) ∧
      PublicRegisters known (runDecoded code s) (runDecoded code t) := by
  obtain ⟨_, a⟩ := Crypto.Poly1305.ARM64.fragment_replay check siteS textS liveS
  obtain ⟨_, b⟩ := Crypto.Poly1305.ARM64.fragment_replay check siteT textT liveT
  have sharedTrace := replay_public a b same (by intro impossible; rw [flags] at impossible; contradiction) checked
  exact ⟨paired_local (routine := .wrapper) a b (Crypto.Poly1305.ARM64.checkStraightLine_permitted check) sharedTrace.1,
    sharedTrace.2⟩

theorem entry_public {base : Word} {c d : Call base} (same : SamePublic c d) :
    Paired base c.cpu d.cpu (seeded c.cpu) (seeded d.cpu) := by
  obtain ⟨_, pcS, liveS⟩ := saved_control c
  obtain ⟨_, pcT, liveT⟩ := saved_control d
  have eS := enter_fresh c
  have eT := enter_fresh d
  have frame := callerEnter_tracePublic 96#12 (c.entry.trans d.entry.symm) same.stack c.stackAligned
    d.stackAligned (save_aligned c) (save_aligned d) (save_write c) (save_write d)
  have save := local_fragment power_decodes.1
    (by simpa using c.entry) (by simpa using d.entry) c.wrapper d.wrapper
    (liveS.trans c.running) (liveT.trans d.running) frame
  have stS := (saved_control c).1
  have stT := (saved_control d).1
  have keepsS := (decoded_register_frame (· == 0) powerSave c.cpu (by decide +kernel)).regs 0 (by decide)
  have keepsT := (decoded_register_frame (· == 0) powerSave d.cpu (by decide +kernel)).regs 0 (by decide)
  have there : PublicRegisters [0] (saved c.cpu) (saved d.cpu) :=
    ⟨pcS.trans pcT.symm, stS.trans ((congrArg (· - 192#64) same.stack).trans stT.symm), by
      intro r hit
      replace hit := List.mem_singleton.mp hit
      subst r
      exact keepsS.trans (same.source.trans keepsT.symm)⟩
  obtain ⟨pS, pT⟩ := save.paths
  have seeded := checked_public_fragment power_decodes.2.1 pcS pcT
    (pS.code c.wrapper) (pT.code d.wrapper) eS.path.running eT.path.running
    there (by decide +kernel) (by decide +kernel)
  exact save.trans seeded.1

theorem loop_public {base : Word} {c d : Call base} (same : SamePublic c d)
    (n : Nat) (fits : n ≤ 255) :
    Paired base (seeded c.cpu) (seeded d.cpu) (iterate base (seeded c.cpu) n) (iterate base (seeded d.cpu) n) := by
  have initS := entry_round_setup c (enter_fresh c)
  have initT := entry_round_setup d (enter_fresh d)
  rw [same.expBytes] at initS
  induction n with
  | zero =>
    exact ⟨[], .nil _ (enter_fresh c).path.running, .nil _ (enter_fresh d).path.running⟩
  | succ n ih =>
    have cut : n < 255 := by omega
    have a := loop_setup initS n cut
    have b := loop_setup initT n cut
    have stack := a.stack.position.trans ((congrArg (· - 192#64) same.stack).trans b.stack.position.symm)
    have ptr := a.pointer.trans (same.expAddress.trans b.pointer.symm)
    exact (ih (by omega)).trans (round_public a b stack ptr)

open Crypto.ARM64.Imported (sp_immediate_observation_eq)
open Crypto.HMACSHA256.ARM64 (frameReturnEvents restoreCode restore_code_events)
open Crypto.Poly1305.ARM64 (callerLeave releaseLocals release_locals)

private theorem callerLeave_tracePublic (locals : BitVec 12) {s t : Arm64.State}
    (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (alignedS : ((s.sp + locals.zeroExtend 64) &&& 15#64 == 0#64) = true)
    (alignedT : ((t.sp + locals.zeroExtend 64) &&& 15#64 == 0#64) = true)
    (readS : ∀ i : Fin 12,
      s.mem.canRead (s.sp + locals.zeroExtend 64 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (readT : ∀ i : Fin 12,
      t.mem.canRead (t.sp + locals.zeroExtend 64 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (returnAddress : s.mem.read64 (s.sp + locals.zeroExtend 64 + 8#64) =
      t.mem.read64 (t.sp + locals.zeroExtend 64 + 8#64)) :
    decodedEvents (callerLeave locals) s = decodedEvents (callerLeave locals) t := by
  let releasedS := releaseLocals s locals
  let releasedT := releaseLocals t locals
  have first := sp_immediate_observation_eq .ADD locals false s t pc sp
  have lastPc : releasedS.pc = releasedT.pc := congrArg (· + 4#64) pc
  have lastSp : releasedS.sp = releasedT.sp := congrArg (· + locals.zeroExtend 64) sp
  have retS : decodedEvents (restoreCode 96#64) releasedS =
      frameReturnEvents releasedS.pc releasedS.sp 96#64 (releasedS.mem.read64 (releasedS.sp + 8#64)) :=
    restore_code_events releasedS 96#64 alignedS readS
  have retT : decodedEvents (restoreCode 96#64) releasedT =
      frameReturnEvents releasedT.pc releasedT.sp 96#64 (releasedT.mem.read64 (releasedT.sp + 8#64)) :=
    restore_code_events releasedT 96#64 alignedT readT
  have eventTails : frameReturnEvents releasedS.pc releasedS.sp 96#64 (releasedS.mem.read64 (releasedS.sp + 8#64)) =
      frameReturnEvents releasedT.pc releasedT.sp 96#64 (releasedT.mem.read64 (releasedT.sp + 8#64)) := by
    have sameLR : releasedS.mem.read64 (releasedS.sp + 8#64) = releasedT.mem.read64 (releasedT.sp + 8#64) :=
      returnAddress
    exact congrArg₂ (fun here top => frameReturnEvents here top 96#64 (releasedS.mem.read64 (releasedS.sp + 8#64)))
      lastPc lastSp |>.trans (congrArg (frameReturnEvents releasedT.pc releasedT.sp 96#64) sameLR)
  have rest : decodedEvents (restoreCode 96#64) releasedS = decodedEvents (restoreCode 96#64) releasedT :=
    retS.trans (eventTails.trans retT.symm)
  change instructionObservation (.addSubImm .W64 .ADD .sp .sp locals false) s ::
      decodedEvents (restoreCode 96#64) (Arm64.execInstWithSvc Arm64.noSyscalls (.addSubImm .W64 .ADD .sp .sp locals false) s) =
    instructionObservation (.addSubImm .W64 .ADD .sp .sp locals false) t ::
      decodedEvents (restoreCode 96#64) (Arm64.execInstWithSvc Arm64.noSyscalls (.addSubImm .W64 .ADD .sp .sp locals false) t)
  rw [show Arm64.execInstWithSvc Arm64.noSyscalls (.addSubImm .W64 .ADD .sp .sp locals false) s = releasedS from release_locals s locals,
    show Arm64.execInstWithSvc Arm64.noSyscalls (.addSubImm .W64 .ADD .sp .sp locals false) t = releasedT from release_locals t locals]
  exact congrArg₂ List.cons first rest

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem tail_public {base : Word} {c d : Call base} {s t : State}
    (a : BodyRun c s) (b : BodyRun d t) (same : SamePublic c d) :
    Paired base s t (returned s) (returned t) := by
  have readyS := exit_ready a
  have readyT := exit_ready b
  have sp := a.stack.position.trans ((congrArg (· - 192#64) same.stack).trans b.stack.position.symm)
  have sharedTrace : PublicRegisters [19] s t :=
    ⟨a.instruction.trans b.instruction.symm, sp, by
      intro r hit
      replace hit := List.mem_singleton.mp hit
      subst r
      exact a.target.trans (same.destination.trans b.target.symm)⟩
  obtain ⟨copies, _⟩ := checked_public_fragment power_decodes.2.2.2.2.2.2.2.2.2.2.1
    a.instruction b.instruction (a.path.code c.wrapper) (b.path.code d.wrapper)
    readyS.copy.path.running readyT.copy.path.running sharedTrace (by decide +kernel) (by decide +kernel)
  obtain ⟨copyS, copyT⟩ := copies.paths
  have topS : (copied s).sp + 96#64 = c.cpu.sp - 96#64 := by
    rw [readyS.frame, BitVec.sub_add_cancel]
  have topT : (copied t).sp + 96#64 = d.cpu.sp - 96#64 := by
    rw [readyT.frame, BitVec.sub_add_cancel]
  have oldSP : (copied s).sp = (copied t).sp :=
    readyS.frame.trans ((congrArg (fun p => p - 96#64 - 96#64) same.stack).trans readyT.frame.symm)
  have retainS := Crypto.AES128CTR.ARM64.caller_restores c.cpu (copied s) 96#12 readyS.aligned
    readyS.readable readyS.values readyS.frame (copyS.running.trans c.running.symm)
  have retainT := Crypto.AES128CTR.ARM64.caller_restores d.cpu (copied t) 96#12 readyT.aligned
    readyT.readable readyT.values readyT.frame (copyT.running.trans d.running.symm)
  have observed : decodedEvents powerRestore (copied s) = decodedEvents powerRestore (copied t) := by
    apply callerLeave_tracePublic 96#12
      (readyS.site.trans readyT.site.symm) oldSP
    · change ((copied s).sp + 96#64 &&& 15#64 == 0#64) = true
      rw [topS, readyS.aligned]
      rfl
    · change ((copied t).sp + 96#64 &&& 15#64 == 0#64) = true
      rw [topT, readyT.aligned]
      rfl
    · intro i
      change (copied s).mem.canRead ((copied s).sp + 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
      rw [topS]
      exact readyS.readable i
    · intro i
      change (copied t).mem.canRead ((copied t).sp + 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
      rw [topT]
      exact readyT.readable i
    · change (copied s).mem.read64 ((copied s).sp + 96#64 + 8#64) =
        (copied t).mem.read64 ((copied t).sp + 96#64 + 8#64)
      rw [topS, topT]
      exact (readyS.values 1).trans (same.link.trans (readyT.values 1).symm)
  have epilogue := local_fragment power_decodes.2.2.2.2.2.2.2.2.2.2.2 readyS.site readyT.site
    (copyS.code (a.path.code c.wrapper)) (copyT.code (b.path.code d.wrapper))
    (retainS.2.2.1.trans c.running) (retainT.2.2.1.trans d.running) observed
  exact copies.trans epilogue

theorem whole_public {base : Word} {c d : Call base} (same : SamePublic c d) :
    Paired base c.cpu d.cpu (returned (finished c)) (returned (finished d)) :=
  (entry_public same).trans ((loop_public same 255 (by decide)).trans (tail_public (body_run c) (body_run d) same))

end Crypto.Ed25519.FePow.ARM64
