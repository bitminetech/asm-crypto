import Proofs.Poly1305.RISCV64MacPrepare

namespace Crypto.Poly1305.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.ARM64.Imported (address_delta)
open Crypto.HMACSHA256 (copy_offset_distance)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside)

structure MacAbsorbed (base : Word) (call : MacInvocation base) (out : CPU) : Prop where
  pc : out.pc = routineAddress base .authenticate + 0x8c#64
  sp : out.reg 2#5 = macWorkspace call.cpu
  target : out.reg 19#5 = (macTagRegion call.cpu).base
  accumulator : stateAccumulator out.mem (macWorkspace call.cpu) =
    macAccumulator (macLow call) (macHigh call) call.message.bytes
  reduced : stateAccumulator out.mem (macWorkspace call.cpu) < 4 * radix ^ 2 + radix
  frame : ∀ p, 24 ≤ (p - (macStackRegion call.cpu).base).toNat → 24 ≤ (p - macWorkspace call.cpu).toNat →
    32 ≤ (p - macTailBuffer call.cpu).toNat → out.mem.cells p = (macInitialMemory call).cells p

set_option maxRecDepth 8192 in
private theorem mac_init_key_word {base : Word} (call : MacInvocation base) (s : CPU)
    (facts : MacFullResult base call s) (i : Nat) (lo : 3 ≤ i) (hi : i < 8) :
    s.mem.read64 (macWorkspace call.cpu + BitVec.ofNat 64 (8 * i)) = initWord (macKeyWords call) i := by
  rw [← initStateMemory_limb (macFrame call.cpu) (macWorkspace call.cpu) (macKeyWords call) i hi]
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have lane := j.isLt
  apply Eq.trans (facts.frame _ ?_ ?_)
  · exact macFull_workspace_frame call (8 * i + j.val) (by omega)
  · rw [mac_workspace, BitVec.add_assoc, address_delta]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  · rw [address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

private theorem fullMemory_away_from_tail {base : Word} (call : MacInvocation base) (p : Word)
    (apart : 32 ≤ (p - macTailBuffer call.cpu).toNat) :
    (macFullMemory call).cells p = (macInitialMemory call).cells p := by
  unfold macFullMemory
  apply writeWords_outside
  have ctrl : macFullControl call = macTailBuffer call.cpu + 16#64 := by
    rw [mac_control_address, mac_tail_address, BitVec.add_assoc]; rfl
  rw [ctrl, copy_offset_distance _ _ 16 (by omega)]
  omega

structure MacTailCallTrace {base : Word} (call : MacInvocation base) (ready : CPU)
    (events : List (List Access)) : Prop where
  trace :
    ∃ out, let inside := enteredCall base .macTail ready
      BlocksEntry inside false ∧
      BlocksReplay (routineAddress base .absorb) inside (blocksPath (blocksInputCount inside)) events.tail out ∧
      events = (callInstruction .macTail).accesses ready :: events.tail

inductive MacAbsorbedTrace {base : Word} (call : MacInvocation base) : List (List Access) → Prop where
  | allFull {s : CPU} {events : List (List Access)}
      (finish : MacFullResult base call s) (front : MacFullTrace call events)
      (empty : (macRemainder call).size = 0) :
      MacAbsorbedTrace call (events ++ observations macTailGuard s)
  | shortTail {s ready : CPU} {first prep last : List (List Access)}
      (full : MacFullResult base call s) (front : MacFullTrace call first)
      (tail : MacTailSetup base call s.mem ready) (setup : MacTailPrepTrace call s prep)
      (body : MacTailCallTrace call ready last) (nonzero : 0 < (macRemainder call).size) :
      MacAbsorbedTrace call (first ++ prep ++ last)

attribute [local irreducible] execute

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9400000 in
private theorem mac_tail_call {base : Word} (call : MacInvocation base) {full ready : CPU} {first : List (List Access)}
    (prior : LinkedReplay macRoutines base call.cpu first ready) (state : MacFullResult base call full)
    (setup : MacTailSetup base call full.mem ready) (nonzero : 0 < (macRemainder call).size) :
    ∃ out events, LinkedReplay macRoutines base call.cpu (first ++ events) out ∧ events.length ≤ 2568 ∧
      MacAbsorbed base call out ∧ MacTailCallTrace call ready events := by
  let label := CallLabel.macTail
  let inside := enteredCall base label ready
  have member : CallRoutine.authenticate ∈ macRoutines := by simp [macRoutines]
  have callee : CallRoutine.absorb ∈ macRoutines := by simp [macRoutines]
  have site := prior.callReady label setup.pc call.code call.codeGrants member callee
  have mem : inside.mem = ready.mem := rfl
  have sp : inside.reg 2#5 = macWorkspace call.cpu :=
    (enteredCall_reg _ _ _ _ (by decide)).trans setup.stack
  have floor : stackFloor inside = (macStackRegion call.cpu).base := by
    rw [stackFloor, sp, mac_workspace, BitVec.add_sub_cancel]
  have h0 : inside.reg 10#5 = macWorkspace call.cpu :=
    (enteredCall_reg _ _ _ _ (by decide)).trans setup.stateArg
  have h1 : inside.reg 11#5 = macTailBuffer call.cpu :=
    (enteredCall_reg _ _ _ _ (by decide)).trans setup.sourceArg
  have control : inside.reg 12#5 = macFullControl call :=
    (enteredCall_reg _ _ _ _ (by decide)).trans setup.controlArg
  have h2 : blocksInputCount inside = 16 := by
    rw [blocksInputCount, blocksCountWord, enteredCall_reg _ _ _ 12#5 (by decide), mem]
    exact congrArg BitVec.toNat setup.countWord
  have h3 : blocksPadWord inside = 0#64 := by
    rw [blocksPadWord, enteredCall_reg _ _ _ 12#5 (by decide), mem]
    exact setup.padWord
  have original (i : Nat) (hi : i < 8) :
      inside.mem.read64 (inside.reg 10#5 + BitVec.ofNat 64 (8 * i)) =
      full.mem.read64 (macWorkspace call.cpu + BitVec.ofNat 64 (8 * i)) := by
    rw [mem, h0]
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply setup.frame
    rw [macTailBuffer, Crypto.ARM64.Imported.bv_add_sub_add_left]
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    have := j.isLt
    omega
  have old : stateAccumulator inside.mem (inside.reg 10#5) = stateAccumulator full.mem (macWorkspace call.cpu) := by
    have zero : inside.mem.read64 (inside.reg 10#5) = full.mem.read64 (macWorkspace call.cpu) := by
      have h := original 0 (by decide)
      change inside.mem.read64 (inside.reg 10#5 + 0#64) = full.mem.read64 (macWorkspace call.cpu + 0#64) at h
      simpa only [BitVec.add_zero] using h
    have one : inside.mem.read64 (inside.reg 10#5 + 8#64) = full.mem.read64 (macWorkspace call.cpu + 8#64) :=
      original 1 (by decide)
    have two : inside.mem.read64 (inside.reg 10#5 + 16#64) = full.mem.read64 (macWorkspace call.cpu + 16#64) :=
      original 2 (by decide)
    rw [stateAccumulator, stateAccumulator, zero, one, two]
  have keyWord (i : Nat) (lo : 3 ≤ i) (hi : i < 8) : limb inside i = initWord (macKeyWords call) i :=
    (original i hi).trans (mac_init_key_word call _ state i lo hi)
  have access : BlocksGrants inside := by
    refine ⟨by rw [floor]; exact mac_stack_aligned call, by rw [h0]; exact mac_workspace_aligned call, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h1, macTailBuffer]
      exact aligned_add _ _ (mac_workspace_aligned call) (by decide)
    · rw [control, macFullControl, macControl]
      exact aligned_add _ _ (mac_workspace_aligned call) (by decide)
    · rw [mem, control, mac_control_address]
      exact prior.read_grant _ _ (call.stack_canRead 112 8 (by decide))
    · rw [mem, control, mac_control_address, BitVec.add_assoc]
      exact prior.read_grant _ _ (call.stack_canRead 120 8 (by decide))
    · intro i w hi
      rw [mem, floor]
      exact prior.read_grant _ _ (call.stack_canRead i w (by omega))
    · intro i w hi
      rw [mem, floor, prior.write_grant]
      exact call.stack_canWrite i w (by omega)
    · intro i w hi
      rw [h2] at hi
      rw [mem, h1, mac_tail_address, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact prior.read_grant _ _ (call.stack_canRead (96 + i) w (by omega))
    · intro i hi
      rw [mem, h0, mac_workspace, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact prior.read_grant _ _ (call.stack_canRead (32 + 8 * i) 8 (by omega))
    · intro i hi
      rw [mem, h0, mac_workspace, BitVec.add_assoc, ← BitVec.ofNat_add, prior.write_grant]
      exact call.stack_canWrite (32 + 8 * i) 8 (by omega)
  have entry : BlocksEntry inside false := by
    refine ⟨?_, ?_, h3, by rw [old]; exact state.reduced, ?_, ?_, ?_, ?_⟩
    · intro i hi a b clash
      rw [h0, floor, mac_workspace, BitVec.add_assoc, ← BitVec.ofNat_add] at clash
      have terms := congrArg (fun p => (p - (macStackRegion call.cpu).base).toNat) clash
      simp only [BitVec.add_assoc, address_delta, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at terms
      have := a.isLt
      have := b.isLt
      omega
    · intro i hi
      rw [h2] at hi
      rw [h1, floor, mac_tail_address, BitVec.add_assoc, address_delta]
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      omega
    · rw [keyWord 3 (by decide) (by decide)]; exact clampLow_lt _
    · rw [keyWord 4 (by decide) (by decide)]; exact clampHigh_lt _
    · rw [keyWord 4 (by decide) (by decide)]; exact clampHigh_divisible _
    · rw [keyWord 4 (by decide) (by decide), keyWord 5 (by decide) (by decide)]; exact clampHigh_scaled _
  have code := (prior.keeps_code (call.codeGrants .absorb callee) (call.code .absorb callee)).1
  have img : BlocksCode (routineAddress base .absorb) inside := ⟨code.align, mem.symm ▸ code.executable⟩
  obtain ⟨events, run, serial, body⟩ := blocks_call label ready site rfl member callee false entry img access
  let out := execute (blocksPath (blocksInputCount inside)) inside
  have input : messageAt inside.mem (inside.reg 11#5) (blocksInputCount inside) = macTail (macRemainder call) := by
    rw [mem, h1, h2]
    exact setup.message
  have acc := serial.exactAccumulator
  change stateAccumulator out.mem (inside.reg 10#5) = _ at acc
  have narrow : (macRemainder call).size < 16 := by rw [mac_remainder_size]; omega
  rw [keyWord 3 (by decide) (by decide), keyWord 4 (by decide) (by decide), input, old, h0,
    state.accumulator, nativeAbsorb_macTail _ _ _ _ narrow] at acc
  have exactValue : stateAccumulator out.mem (macWorkspace call.cpu) = macAccumulator (macLow call) (macHigh call) call.message.bytes := by
    unfold macAccumulator
    change _ = if (macRemainder call).size = 0 then _ else _
    rw [if_neg (Nat.ne_of_gt nonzero)]
    exact acc
  have tag := (blocks_replay_keeps body 19#5 (by decide +kernel)).trans (enteredCall_reg base label ready 19#5 (by decide))
  refine ⟨out, events, prior.append run.replay, ?_,
    ⟨?_, run.stack.trans setup.stack, tag.trans setup.target, exactValue, ?_, ?_⟩,
    ⟨⟨out, entry, body, run.observation⟩⟩⟩
  · have len := body.event_count
    rw [h2] at len
    have cost := len.trans_le (show (blocksPath 16).length ≤ 2567 by decide +kernel)
    cases events <;> simp only [List.tail_nil, List.tail_cons, List.length_nil, List.length_cons] at cost ⊢ <;> omega
  · rw [show out.pc = resume base label from run.returns, resume, callPC, BitVec.add_assoc]
    rfl
  · rw [← h0]
    exact serial.reduced
  · intro p a b c
    have keep := serial.frame p (by rwa [floor]) (by rwa [h0])
    rw [mem, setup.frame p c] at keep
    exact keep.trans ((state.frame p a b).trans (fullMemory_away_from_tail call p c))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8500000 in
theorem mac_absorb_all {base : Word} (call : MacInvocation base) :
    ∃ out events, LinkedReplay macRoutines base call.cpu events out ∧
      events.length ≤ 2831 + 160 * macFullLength call.message.bytes.size ∧ MacAbsorbed base call out ∧
      MacAbsorbedTrace call events := by
  obtain ⟨full, first, prior, cost, facts, frontTrace⟩ := mac_absorb_full call
  by_cases empty : (macRemainder call).size = 0
  · let out := execute macTailGuard full
    obtain ⟨mem, pc, _, stack, _, tag, _⟩ := mac_tail_guard_effect full
    have count : (full.reg 20#5).toNat = call.message.bytes.size := by
      rw [facts.count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (length_fits call)]
    have taken : full.reg 20#5 &&& 15#64 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [remainder_mask, count, ← mac_remainder_size call, empty]
      rfl
    have start : full.pc = routineAddress base .authenticate + 0x48#64 := by
      rw [facts.pc, resume, callPC, BitVec.add_assoc]
      rfl
    have terminal : out.pc = routineAddress base .authenticate + 0x8c#64 := by
      rw [pc, if_pos taken, start, BitVec.add_assoc]
      rfl
    have member : CallRoutine.authenticate ∈ macRoutines := by simp [macRoutines]
    have rights : DataGrants macTailGuard full := by apply data_grants_of_events; change ∀ a ∈ ([] : List Access), _; simp
    obtain ⟨events, run, fork⟩ := prior.fragment member mac_fragments_checked.2.2.1 start
      (call.code _ member) (call.codeGrants _ member) rights
    have result : stateAccumulator out.mem (macWorkspace call.cpu) = macAccumulator (macLow call) (macHigh call) call.message.bytes := by
      unfold macAccumulator
      change _ = if (macRemainder call).size = 0 then _ else _
      rw [if_pos empty, mem]
      exact facts.accumulator
    refine ⟨out, first ++ events, run, ?_, ⟨terminal, stack.trans facts.stack, tag.trans facts.target, result,
      by rw [mem]; exact facts.reduced, fun p a b c => ?_⟩, ?_⟩
    · rw [List.length_append, fork.event_count]
      change first.length + 2 ≤ _
      omega
    · rw [mem]
      exact (facts.frame p a b).trans (fullMemory_away_from_tail call p c)
    · rw [fork.observations_eq]
      exact .allFull facts frontTrace empty
  · have positive : 0 < (macRemainder call).size := Nat.pos_of_ne_zero empty
    obtain ⟨ready, setupEvents, setup, setupCost, state, trace⟩ := mac_prepare_tail call prior facts positive
    obtain ⟨out, events, run, bound, final, body⟩ := mac_tail_call call setup facts state positive
    refine ⟨out, first ++ setupEvents ++ events, run, ?_, final, .shortTail facts frontTrace state trace body positive⟩
    rw [List.length_append, List.length_append]
    omega

end Crypto.Poly1305.RISCV64
