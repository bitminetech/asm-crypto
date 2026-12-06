import Proofs.Ed25519FePow.ARM64Loop
import Proofs.Ed25519FePow.ARM64ProbeTrace
import Proofs.Ed25519PublicKey.ARM64PointFieldTrace

namespace Crypto.Ed25519.FePow.ARM64

open Arm64
open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay fieldOperations fieldCallee_tracePublic linkedInstruction linkedBranch
  linkedBranch_effect powerLatch_public field_result)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length)
open Crypto.Poly1305.ARM64 (checkStraightLine checkStraightLine_permitted fragment_replay)

theorem PowerPath.observed {base : Word} {s : State} {code : List Instr}
    {events : List InstructionObservation} {out : State}
    (ran : Crypto.Poly1305.ARM64.Replay (powerProgram base) s code events out)
    (allowed : code.all Crypto.Poly1305.ARM64.localInstruction = true) :
    LinkedReplay s (decodedEvents code s) out := by
  have forms : code.all linkedInstruction = true := by
    apply List.all_eq_true.mpr
    intro i seen
    simp [linkedInstruction, List.all_eq_true.mp allowed i seen]
  exact ran.decoded_events ▸ LinkedReplay.from ran forms

theorem fragment_observed {base : Word} {s : State} {off : Nat} {code : List Instr}
    (decoded : checkStraightLine powerProgram off code = true)
    (pc : s.pc = base + BitVec.ofNat 64 off) (text : (powerProgram base).CodeLoaded s.mem)
    (awake : (runDecoded code s).status = .Running) :
    LinkedReplay s (decodedEvents code s) (runDecoded code s) := by
  obtain ⟨_, ran⟩ := fragment_replay decoded pc text awake
  exact PowerPath.observed ran (checkStraightLine_permitted decoded)

private theorem arguments_public (product : Bool) {s t : State}
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents (if product then powerProductArgs else powerSquareArgs) s =
      decodedEvents (if product then powerProductArgs else powerSquareArgs) t := by
  cases product <;>
    change ([⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩,
      ⟨s.pc + 4#64, s.pc + 4#64 + 4#64, s.sp, s.sp, []⟩,
      ⟨s.pc + 4#64 + 4#64, s.pc + 4#64 + 4#64 + 4#64, s.sp, s.sp, []⟩] : List InstructionObservation) =
      [⟨t.pc, t.pc + 4#64, t.sp, t.sp, []⟩,
       ⟨t.pc + 4#64, t.pc + 4#64 + 4#64, t.sp, t.sp, []⟩,
       ⟨t.pc + 4#64 + 4#64, t.pc + 4#64 + 4#64 + 4#64, t.sp, t.sp, []⟩] <;> rw [pc, sp]

set_option maxRecDepth 8192 in
private theorem multiply_trace {base d : Word} {product : Bool}
    {s t u v : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (site : (runDecoded (if product then powerProductArgs else powerSquareArgs) s).pc =
      (runDecoded (if product then powerProductArgs else powerSquareArgs) t).pc)
    (firstA : let code := if product then powerProductArgs else powerSquareArgs
      LinkedReplay s (decodedEvents code s) (runDecoded code s))
    (firstB : let code := if product then powerProductArgs else powerSquareArgs
      LinkedReplay t (decodedEvents code t) (runDecoded code t))
    (linkA : Crypto.Ed25519.PublicKey.ARM64.BranchPath powerProgram base
      (runDecoded (if product then powerProductArgs else powerSquareArgs) s) d)
    (linkB : Crypto.Ed25519.PublicKey.ARM64.BranchPath powerProgram base
      (runDecoded (if product then powerProductArgs else powerSquareArgs) t) d)
    (runA : PowerMulPath base (linkedBranch (runDecoded (if product then powerProductArgs else powerSquareArgs) s) d) u)
    (runB : PowerMulPath base (linkedBranch (runDecoded (if product then powerProductArgs else powerSquareArgs) t) d) v) :
    ∃ events, LinkedReplay s events u ∧ LinkedReplay t events v ∧ events.length ≤ 4096 := by
  let code := if product then powerProductArgs else powerSquareArgs
  let x := runDecoded code s
  let y := runDecoded code t
  have spA : x.sp = s.sp := by cases product <;> rfl
  have spB : y.sp = t.sp := by cases product <;> rfl
  have atSite : x.sp = y.sp := spA.trans (sp.trans spB.symm)
  have argsA : let st := linkedBranch x d
      st.readReg64 .x0 = s.sp + 32#64 ∧ st.readReg64 .x1 = s.sp + 32#64 ∧
        st.readReg64 .x2 = s.sp + (if product then 0#64 else 32#64) ∧ st.sp = s.sp := by
    cases product
    · exact ⟨(call_arguments s 32#12 d).1, (call_arguments s 32#12 d).2.1,
        (call_arguments s 32#12 d).2.2.1, (call_arguments s 32#12 d).2.2.2.1⟩
    · exact ⟨(call_arguments s 0#12 d).1, (call_arguments s 0#12 d).2.1,
        (call_arguments s 0#12 d).2.2.1, (call_arguments s 0#12 d).2.2.2.1⟩
  have argsB : let st := linkedBranch y d
      st.readReg64 .x0 = t.sp + 32#64 ∧ st.readReg64 .x1 = t.sp + 32#64 ∧
        st.readReg64 .x2 = t.sp + (if product then 0#64 else 32#64) ∧ st.sp = t.sp := by
    cases product
    · exact ⟨(call_arguments t 32#12 d).1, (call_arguments t 32#12 d).2.1,
        (call_arguments t 32#12 d).2.2.1, (call_arguments t 32#12 d).2.2.2.1⟩
    · exact ⟨(call_arguments t 0#12 d).1, (call_arguments t 0#12 d).2.1,
        (call_arguments t 0#12 d).2.2.1, (call_arguments t 0#12 d).2.2.2.1⟩
  have enterA := linkedBranch_effect x d
  have enterB := linkedBranch_effect y d
  have same : PublicRegisters [0#5, 1#5, 2#5, 30#5] (linkedBranch x d) (linkedBranch y d) := by
    refine ⟨enterA.target.trans ((congrArg (· + d) site).trans enterB.target.symm),
      argsA.2.2.2.trans (sp.trans argsB.2.2.2.symm), ?_⟩
    intro r seen
    simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with rfl | rfl | rfl | rfl
    · rw [show (linkedBranch x d).readReg64 .x0 = _ from argsA.1,
        show (linkedBranch y d).readReg64 .x0 = _ from argsB.1, sp]
    · rw [show (linkedBranch x d).readReg64 .x1 = _ from argsA.2.1,
        show (linkedBranch y d).readReg64 .x1 = _ from argsB.2.1, sp]
    · rw [show (linkedBranch x d).readReg64 .x2 = _ from argsA.2.2.1,
        show (linkedBranch y d).readReg64 .x2 = _ from argsB.2.2.1, sp]
    · exact enterA.link.trans ((congrArg (· + 4#64) site).trans enterB.link.symm)
  obtain ⟨ea, bodyA⟩ := runA
  obtain ⟨eb, bodyB⟩ := runB
  have observed := fieldCallee_tracePublic .mul bodyA bodyB same
  have permitted : (fieldOperations .mul).all linkedInstruction = true := by decide +kernel
  have bodyA' := LinkedReplay.from bodyA permitted
  have bodyB' : LinkedReplay (linkedBranch y d) ea v := observed.symm ▸ LinkedReplay.from bodyB permitted
  have head := arguments_public product pc sp
  have branch : instructionObservation (.bl d) x = instructionObservation (.bl d) y := by
    change (⟨x.pc, x.pc + d, x.sp, x.sp, []⟩ : InstructionObservation) =
      ⟨y.pc, y.pc + d, y.sp, y.sp, []⟩
    rw [site, atSite]
  have allowed : ([.bl d] : List Instr).all linkedInstruction = true := by
    simp [linkedInstruction, Crypto.Ed25519.PublicKey.ARM64.linkedControl]
  have left := (firstA.append (LinkedReplay.from linkA allowed)).append bodyA'
  have right := (firstB.append (LinkedReplay.from linkB allowed)).append bodyB'
  rw [← head, ← branch] at right
  have n : ea.length = (fieldOperations .mul).length := by rw [bodyA.decoded_events, decodedEvents_length]
  refine ⟨_, left, right, ?_⟩
  simp only [List.length_append, decodedEvents_length, List.length_cons, List.length_nil, n]
  cases product <;> decide +kernel

private theorem probe_trace {base s} (p : PowerProbeExecution base s) :
    LinkedReplay s (decodedEvents powerProbe s) (powerChosen s) := by
  obtain ⟨_, load⟩ := p.load
  have replay := (load.append p.shift).append p.branch
  have shape : (powerProbeLoad ++ [Crypto.X25519.Invert.ARM64.variableShift]) ++
      [Crypto.X25519.Invert.ARM64.skipProduct] = powerProbe := rfl
  rw [shape] at replay
  have allowed : powerProbe.all linkedInstruction = true := by decide +kernel
  exact replay.decoded_events ▸ LinkedReplay.from replay allowed

private theorem counter_after_probe (s : State) (i : Fin 255) (e : Nat) (p : ProbeInput i e s) :
    (powerChosen s).readReg64 .x20 = BitVec.ofNat 64 i.val :=
  (probe_keeps_saved s 1).trans p.counter

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem round_trace {base s t i e} (a : PowerRoundPlacement base s i e)
    (b : PowerRoundPlacement base t i e) (sp : s.sp = t.sp) (pointer : s.readReg64 .x21 = t.readReg64 .x21) :
    ∃ events, LinkedReplay s events (powerRound base s) ∧
      LinkedReplay t events (powerRound base t) ∧ events.length ≤ 8256 := by
  let afterS := powerChosen (squared s)
  let afterT := powerChosen (squared t)
  have nativeA := powerRound_replays base s i e a
  have nativeB := powerRound_replays base t i e b
  have prefA := fragment_observed power_decodes.2.2.1 a.start a.text a.squareLive
  have prefB := fragment_observed power_decodes.2.2.1 b.start b.text b.squareLive
  obtain ⟨_, squareA, squareB, squareCount⟩ := multiply_trace (product := false)
    (a.start.trans b.start.symm) sp (a.squarePC.trans b.squarePC.symm) prefA prefB
    nativeA.squareLink nativeB.squareLink nativeA.square nativeB.square
  have sqStack (u : State) (p : PowerRoundPlacement base u i e) : (squared u).sp = u.sp :=
    (Crypto.Ed25519.PublicKey.ARM64.field_result .mul (squareEntry u) p.square).stack.trans
      (call_arguments u 32#12 (BitVec.ofNat 64 multiplierOffset - 84#64)).2.2.2.1
  have sqSP := (sqStack s a).trans (sp.trans (sqStack t b).symm)
  have sqPtr (u : State) (p : PowerRoundPlacement base u i e) :
      (squared u).readReg64 .x21 = u.readReg64 .x21 := by
    have view := field_result .mul (squareEntry u) p.square
    exact (view.keeps.regs 21 (by decide)).trans (square_keeps u 2)
  have proof := probe_public i e a.probe b.probe (a.squaredPC.trans b.squaredPC.symm)
    sqSP ((sqPtr s a).trans (pointer.trans (sqPtr t b).symm))
  have probeLength : powerProbe.length = 4 := rfl
  have latchLength : powerLatch.length = 2 := rfl
  have first := squareA.append (probe_trace nativeA.probe)
  have second := squareB.append (proof.symm ▸ probe_trace nativeB.probe)
  have spChosen : afterS.sp = afterT.sp :=
    (probe_keeps_stack (squared s)).trans (sqSP.trans (probe_keeps_stack (squared t)).symm)
  have branch (u : State) (p : PowerRoundPlacement base u i e) :
      (powerChosen (squared u)).pc = base + (if e.testBit i.val then 104#64 else 120#64) := by
    rw [(power_chosen _ i e p.probe).1, p.squaredPC]
    cases e.testBit i.val <;> simp only [Bool.false_eq_true, if_false, if_true, BitVec.add_assoc] <;> rfl
  have chosen : ∃ events, LinkedReplay s events (selected base s) ∧
      LinkedReplay t events (selected base t) ∧ events.length ≤ 8224 ∧
      (selected base s).sp = (selected base t).sp ∧
      (selected base s).readReg64 .x20 = BitVec.ofNat 64 i.val ∧
      (selected base t).readReg64 .x20 = BitVec.ofNat 64 i.val := by
    cases take : e.testBit i.val
    · have skipped (u : State) (p : PowerRoundPlacement base u i e) :
          (powerChosen (squared u)).pc ≠ base + 104#64 := by
        have site : (powerChosen (squared u)).pc = base + 120#64 := by simpa [take] using branch u p
        rw [site]
        intro h
        exact (by decide : (120#64 : Word) ≠ 104#64) ((BitVec.add_right_inj base).mp h)
      rw [selected, if_neg (skipped s a), selected, if_neg (skipped t b)]
      exact ⟨_, first, second, by simp only [List.length_append, decodedEvents_length, probeLength, latchLength]; omega,
        spChosen, counter_after_probe _ i e a.probe, counter_after_probe _ i e b.probe⟩
    · have goA : afterS.pc = base + 104#64 := by simpa [afterS, take] using branch s a
      have goB : afterT.pc = base + 104#64 := by simpa [afterT, take] using branch t b
      obtain ⟨_, linkA, runA⟩ := nativeA.product goA
      obtain ⟨_, linkB, runB⟩ := nativeB.product goB
      have pa := a.product goA
      have pb := b.product goB
      have qa := fragment_observed power_decodes.2.2.2.2.2.1 goA pa.text pa.siteLive
      have qb := fragment_observed power_decodes.2.2.2.2.2.1 goB pb.text pb.siteLive
      obtain ⟨_, tailA, tailB, productCount⟩ := multiply_trace (product := true)
        (goA.trans goB.symm) spChosen (pa.site.trans pb.site.symm) qa qb linkA linkB runA runB
      have props (u : State) (p : PowerRoundPlacement base u i e)
          (go : (powerChosen (squared u)).pc = base + 104#64) :
          (multiplied u).sp = (powerChosen (squared u)).sp ∧
          (multiplied u).readReg64 .x20 = BitVec.ofNat 64 i.val := by
        have args := call_arguments (powerChosen (squared u)) 0#12 (BitVec.ofNat 64 multiplierOffset - 116#64)
        have ran := Crypto.Ed25519.PublicKey.ARM64.field_result .mul (productEntry u) (p.product go).field
        exact ⟨ran.stack.trans args.2.2.2.1,
          (ran.keeps.regs 20 (by decide)).trans ((product_keeps u 1).trans (counter_after_probe _ i e p.probe))⟩
      rw [selected, if_pos goA, selected, if_pos goB]
      exact ⟨_, first.append tailA, second.append tailB,
        by simp only [List.length_append, decodedEvents_length, probeLength, latchLength]; omega,
        (props s a goA).1.trans (spChosen.trans (props t b goB).1.symm), (props s a goA).2, (props t b goB).2⟩
  obtain ⟨_, left, right, count, latchSP, countA, countB⟩ := chosen
  have latchA := fragment_observed power_decodes.2.2.2.2.2.2.2.1 a.latch a.latchText a.awake
  have latchB := fragment_observed power_decodes.2.2.2.2.2.2.2.1 b.latch b.latchText b.awake
  have latch := powerLatch_public i countA countB (a.latch.trans b.latch.symm) latchSP
  have common : decodedEvents powerLatch (selected base s) = decodedEvents powerLatch (selected base t) := latch
  exact ⟨_, left.append latchA, right.append (common.symm ▸ latchB),
    by simp only [List.length_append, decodedEvents_length, probeLength, latchLength]; omega⟩

set_option maxRecDepth 8192 in
theorem loop_trace {base : Word} {s t : State} {e : Nat}
    (a : LoopStart base s) (b : LoopStart base t)
    (ca : s.readReg64 .x20 = 254#64) (cb : t.readReg64 .x20 = 254#64)
    (ta : ExponentTable (s.readReg64 .x21) e s) (tb : ExponentTable (t.readReg64 .x21) e t)
    (ga : TableApart (s.readReg64 .x21) s.sp) (gb : TableApart (t.readReg64 .x21) t.sp)
    (stack : s.sp = t.sp) (table : s.readReg64 .x21 = t.readReg64 .x21) :
    ∀ n ≤ 255, ∃ events, LinkedReplay s events (powerLoop base s n) ∧
      LinkedReplay t events (powerLoop base t n) ∧ events.length ≤ n * 8256 := by
  intro n count
  induction n with
  | zero => exact ⟨[], .nil _ a.live, .nil _ b.live, by simp⟩
  | succ n ih =>
    have more : n < 255 := by omega
    have left := loop_cursor a ca ta ga n (by omega)
    have right := loop_cursor b cb tb gb n (by omega)
    have sp := left.stack.trans (stack.trans right.stack.symm)
    have ptr := left.exponent.trans (table.trans right.exponent.symm)
    obtain ⟨_, beforeA, beforeB, used⟩ := ih (by omega)
    obtain ⟨_, afterA, afterB, budget⟩ :=
      round_trace (loop_placements a ca ta ga n more) (loop_placements b cb tb gb n more) sp ptr
    exact ⟨_, beforeA.append afterA, beforeB.append afterB, by rw [List.length_append]; omega⟩

end Crypto.Ed25519.FePow.ARM64
