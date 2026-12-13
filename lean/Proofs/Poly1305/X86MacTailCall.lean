import Proofs.Poly1305.X86MacPrepare

namespace Crypto.Poly1305.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (address_delta bv_add_sub_add_left)
open Crypto.X86_64 (Event byteView byteView_read64 savedReg)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (copy_offset_distance)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Keccak256 (byteLength)

structure MacAbsorbed (base : Word) (call : MacInvocation base) (out : Cpu) : Prop where
  pc : out.rip = routineAddress base .authenticate + 0xb1#64
  live : out.ms = none
  stack : out.regs.get .rsp = macWorkspace call.cpu
  target : out.regs.get .r12 = (macTagRegion call.cpu).base
  accumulator : stateAccumulator (byteView out.mem) (macWorkspace call.cpu) =
    macAccumulator (macLow call) (macHigh call) call.message.bytes
  reduced : stateAccumulator (byteView out.mem) (macWorkspace call.cpu) < 4 * radix ^ 2 + radix
  frame : ∀ p, 80 ≤ (p - (macStackRegion call.cpu).base).toNat → 24 ≤ (p - macWorkspace call.cpu).toNat →
    32 ≤ (p - macTailBuffer call.cpu).toNat → (byteView out.mem).cells p = (macInitialMemory call).cells p

theorem state_off_tail (s : Cpu) (i : Nat) (hi : i < 64) :
    32 ≤ (macWorkspace s + BitVec.ofNat 64 i - macTailBuffer s).toNat := by
  rw [macTailBuffer, bv_add_sub_add_left]
  change 32 ≤ (2 ^ 64 - 64 + i % 2 ^ 64) % 2 ^ 64
  rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
  omega

private theorem key_limb {base : Word} (call : MacInvocation base) {s : Cpu}
    (facts : MacFullResult base call s) (i : Nat) (lo : 3 ≤ i) (hi : i < 8) :
    (byteView s.mem).read64 (macWorkspace call.cpu + BitVec.ofNat 64 (8 * i)) = initWord (macKeyWords call) i := by
  rw [← initStateMemory_limb _ _ _ i hi]
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have lane := j.isLt
  apply facts.frame
  · rw [mac_workspace, BitVec.add_assoc, address_delta]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  · rw [address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [macControl, ← BitVec.sub_sub, address_delta, BitVec.toNat_sub, BitVec.toNat_ofNat]
    rw [show (BitVec.ofNat 64 (8 * i + j.val)).toNat = 8 * i + j.val from
      (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by omega))]
    omega

attribute [local irreducible] execute

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9600000 in
private theorem mac_tail_call {base : Word} (call : MacInvocation base) {full ready : Cpu} {first : List Event}
    (prior : LinkedReplay macRoutines base call.authority call.cpu first ready) (state : MacFullResult base call full)
    (setup : MacTailSetup base call full.mem ready) (nonzero : 0 < (macRemainder call).size) :
    ∃ out events, LinkedReplay macRoutines base call.authority call.cpu (first ++ events) out ∧
      events.length ≤ 2584 ∧ MacAbsorbed base call out ∧
      MacBlocksTrace call .macTail false (macTailBuffer call.cpu) 16 events := by
  let label := CallLabel.macTail
  let inside := enteredCall base label ready
  have member : CallRoutine.authenticate ∈ macRoutines := by simp [macRoutines]
  have callee : CallRoutine.absorb ∈ macRoutines := by simp [macRoutines]
  have site := prior.callReady label setup.pc setup.live call.code call.codeGrants member callee (call.linkWrite setup.stack)
  have floor : stackFloor inside = (macStackRegion call.cpu).base := entered_mac_floor call label ready setup.stack
  have h0 : inside.regs.get .rdi = macWorkspace call.cpu := (enteredCall_reg _ _ _ _ (by decide)).trans setup.stateArg
  have h1 : inside.regs.get .rsi = macTailBuffer call.cpu := (enteredCall_reg _ _ _ _ (by decide)).trans setup.sourceArg
  have control : inside.regs.get .rdx = macControl (macWorkspace call.cpu) :=
    (enteredCall_reg _ _ _ _ (by decide)).trans setup.controlArg
  have ctrlBefore (i : Nat) (hi : i < 16) :
      (byteView inside.mem).cells (inside.regs.get .rdx + BitVec.ofNat 64 i) =
        (byteView ready.mem).cells (ready.regs.get .rdx + BitVec.ofNat 64 i) := by
    rw [control, setup.controlArg]
    apply write_link_preserves call label ready setup.stack
    rw [mac_control_address, BitVec.add_assoc, ← BitVec.ofNat_add,
      copy_offset_distance _ _ 72 (by rw [address_delta]; simp; omega), address_delta]
    simp
    omega
  have low : blocksCountWord inside = 16#64 := by
    unfold blocksCountWord
    rw [byteView_read64]
    trans (byteView ready.mem).read64 (ready.regs.get .rdx)
    · exact read64_eq_of_cells _ (fun i => ctrlBefore i.val (by have := i.isLt; omega))
    · rw [← byteView_read64]
      exact setup.countWord
  have h2 : inputCount inside = 16 := congrArg BitVec.toNat low
  have h3 : blocksPadWord inside = 0#64 := by
    unfold blocksPadWord
    rw [byteView_read64]
    trans (byteView ready.mem).read64 (ready.regs.get .rdx + 8#64)
    · apply read64_eq_of_cells
      intro i
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact ctrlBefore (8 + i.val) (by have := i.isLt; omega)
    · rw [← byteView_read64]
      exact setup.padWord
  have original (i : Nat) (hi : i < 8) :
      (byteView inside.mem).read64 (inside.regs.get .rdi + BitVec.ofNat 64 (8 * i)) =
      (byteView full.mem).read64 (macWorkspace call.cpu + BitVec.ofNat 64 (8 * i)) := by
    rw [h0]
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have jFit := j.isLt
    have away : 80 ≤ (macWorkspace call.cpu + BitVec.ofNat 64 (8 * i + j.val) - (macStackRegion call.cpu).base).toNat := by
      rw [mac_workspace, BitVec.add_assoc, address_delta]
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      omega
    rw [write_link_preserves call label ready setup.stack _ (by rw [copy_offset_distance _ _ 72 (by omega)]; omega)]
    exact setup.frame _ (state_off_tail _ _ (by omega))
  have before : stateAccumulator (byteView inside.mem) (inside.regs.get .rdi) =
      stateAccumulator (byteView full.mem) (macWorkspace call.cpu) := by
    have z := original 0 (by decide)
    change (byteView inside.mem).read64 (inside.regs.get .rdi + 0#64) =
      (byteView full.mem).read64 (macWorkspace call.cpu + 0#64) at z
    rw [BitVec.add_zero, BitVec.add_zero] at z
    rw [stateAccumulator, stateAccumulator, z,
      show (byteView inside.mem).read64 (inside.regs.get .rdi + 8#64) = _ from original 1 (by decide),
      show (byteView inside.mem).read64 (inside.regs.get .rdi + 16#64) = _ from original 2 (by decide)]
  have words (i : Nat) (lo : 3 ≤ i) (hi : i < 8) : limb inside i = initWord (macKeyWords call) i := by
    rw [limb, byteView_read64, original i hi]
    exact key_limb call state i lo hi
  have code := call.codeGrants _ callee
  have entry : BlocksEntry inside false := by
    refine ⟨setup.live, ?_, ?_, ?_, ?_, ?_, ?_, h3, by rw [before]; exact state.reduced, ?_, ?_, ?_, ?_⟩
    · intro i fit
      have size : byteLength blocksInstructions = blocksSize := by decide +kernel
      exact (code.code i (by simpa only [routineInstructions, size] using fit)).1
    · rw [enteredCall_return]
      exact site.canonicalResume
    · intro i hi
      rw [h0, floor, mac_workspace, BitVec.add_assoc, address_delta]
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      omega
    · intro i hi
      rw [h2] at hi
      rw [h1, floor, mac_tail_address, BitVec.add_assoc, address_delta]
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      omega
    · intro i hi
      rw [savedBase_offset, floor, h0, mac_workspace, BitVec.add_assoc, bv_add_sub_add_left]
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      omega
    · intro i hi
      rw [control, floor, mac_control_address, BitVec.add_assoc, ← BitVec.ofNat_add, address_delta]
      simp
      omega
    · rw [words 3 (by decide) (by decide)]; exact clampLow_lt _
    · rw [words 4 (by decide) (by decide)]; exact clampHigh_lt _
    · rw [words 4 (by decide) (by decide)]; exact clampHigh_divisible _
    · rw [words 5 (by decide) (by decide), words 4 (by decide) (by decide)]; exact clampHigh_scaled _
  have rights : BlocksAuthority call.authority inside := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rw [floor]
      exact call.stack_read i (by omega)
    · intro i hi
      rw [floor]
      exact call.stack_write i (by omega)
    · intro i hi
      rw [control, mac_control_address, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact call.stack_read (160 + i) (by omega)
    · intro i hi
      rw [h2] at hi
      rw [h1, mac_tail_address, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact call.stack_read (144 + i) (by omega)
    · intro i hi
      rw [h0, mac_workspace, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact call.stack_read (80 + i) (by omega)
    · intro i hi
      rw [h0, mac_workspace, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact call.stack_write (80 + i) (by omega)
  obtain ⟨events, run, serial, trace⟩ := blocks_call label ready site rfl member callee false entry code rights
  let out := execute (blocksPath (inputCount inside)) inside
  have input : messageAt (byteView inside.mem) (inside.regs.get .rsi) (inputCount inside) = macTail (macRemainder call) := by
    rw [h1, h2, ← setup.message]
    apply messageAt_congr
    intro i hi
    have d : 80 ≤ (macTailBuffer call.cpu + BitVec.ofNat 64 i - (macStackRegion call.cpu).base).toNat := by
      rw [mac_tail_address, BitVec.add_assoc, address_delta]
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      omega
    exact Crypto.ARM64.Imported.read8_of_cell _ (write_link_preserves call label ready setup.stack _
      (by rw [copy_offset_distance _ _ 72 (by omega)]; omega))
  have acc := serial.exactAccumulator
  change stateAccumulator (byteView out.mem) (inside.regs.get .rdi) = _ at acc
  have short : (macRemainder call).size < 16 := by rw [mac_remainder_size]; omega
  rw [words 3 (by decide) (by decide), words 4 (by decide) (by decide), input, before, h0, state.accumulator,
    nativeAbsorb_macTail _ _ _ _ short] at acc
  have result : stateAccumulator (byteView out.mem) (macWorkspace call.cpu) =
      macAccumulator (macLow call) (macHigh call) call.message.bytes := by
    unfold macAccumulator
    change _ = if (macRemainder call).size = 0 then _ else _
    rw [if_neg (Nat.ne_of_gt nonzero)]
    exact acc
  refine ⟨out, events, prior.append run.replay, ?_, ⟨?_, run.running, run.stack.trans setup.stack,
    (run.saved ⟨2, by decide⟩).trans setup.target, result, ?_, ?_⟩, ⟨ready, setup.pc, setup.stack, h0, h1, control, h2, run.observation, entry, trace⟩⟩
  · have len := trace.event_count
    rw [h2] at len
    have cost := len.trans_le (show (blocksPath 16).length ≤ 2583 by decide +kernel)
    cases events <;> simp only [List.tail_nil, List.tail_cons, List.length_nil, List.length_cons] at cost ⊢ <;> omega
  · rw [show out.rip = resume base label from run.returns, resume, callPC, BitVec.add_assoc]
    rfl
  · rw [← h0]
    exact serial.reduced
  · intro p stack stateAway tail
    have words := serial.frame p (by rw [floor]; omega) (by rwa [h0])
    have same : (byteView out.mem).cells p = (byteView inside.mem).cells p := congrArg (fun b => some (none, b)) words
    rw [same, write_link_preserves call label ready setup.stack _ (by rw [copy_offset_distance _ _ 72 (by omega)]; omega),
      setup.frame p tail]
    apply state.frame p stack stateAway
    rw [show macControl (macWorkspace call.cpu) = macTailBuffer call.cpu + 16#64 by
      simp [macControl, macTailBuffer, BitVec.add_assoc], copy_offset_distance _ _ 16 (by omega)]
    omega

structure MacAbsorbedTrace {base : Word} (call : MacInvocation base) (events : List Event) : Prop where
  trace : ∃ first, MacFullTrace call first ∧
    if (macRemainder call).size = 0 then
      ∃ last, events = first ++ last ∧ MacGuardTrace call last
    else
      ∃ setup last, events = first ++ setup ++ last ∧ MacTailPrepTrace call setup ∧
        MacBlocksTrace call .macTail false (macTailBuffer call.cpu) 16 last

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem mac_absorb_all {base : Word} (call : MacInvocation base) :
    ∃ out events, LinkedReplay macRoutines base call.authority call.cpu events out ∧
      events.length ≤ 2750 + 160 * macFullLength call.message.bytes.size ∧ MacAbsorbed base call out ∧ MacAbsorbedTrace call events := by
  obtain ⟨full, first, prior, cost, facts, observed⟩ := mac_absorb_full call
  by_cases empty : (macRemainder call).size = 0
  · let out := execute macTailGuard full
    obtain ⟨mem, pc, live, regs⟩ := mac_tail_guard_effect full facts.live (mac_guard_branch call full facts.pc)
    have count : (full.regs.get .r13).toNat = call.message.bytes.size := by
      rw [facts.count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (length_fits call)]
    have branch : full.regs.get .r13 &&& 15#64 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [remainder_mask, count, ← mac_remainder_size call, empty]
      rfl
    have start := mac_guard_pc facts.pc
    have terminal : out.rip = routineAddress base .authenticate + 0xb1#64 := by
      rw [pc, if_pos branch, start, BitVec.add_assoc]
      rfl
    have slot (r : GPR) (ne : r ≠ .r14) : out.regs.get r = full.regs.get r := by
      rw [regs]
      exact Regs.get_set_ne _ _ _ _ (Ne.symm ne)
    have member : CallRoutine.authenticate ∈ macRoutines := by simp [macRoutines]
    obtain ⟨events, run, fork⟩ := prior.fragment member mac_fragments_checked.2.2.1 start
      (call.code _ member) (call.codeGrants _ member) (mac_guard_grants _ _) live
    have result : stateAccumulator (byteView out.mem) (macWorkspace call.cpu) =
        macAccumulator (macLow call) (macHigh call) call.message.bytes := by
      unfold macAccumulator
      change _ = if (macRemainder call).size = 0 then _ else _
      rw [if_pos empty, mem]
      exact facts.accumulator
    refine ⟨out, first ++ events, run, ?_, ⟨terminal, live, (slot .rsp (by decide)).trans facts.stack,
      (slot .r12 (by decide)).trans facts.target, result,
      by rw [mem]; exact facts.reduced, fun p a b c => ?_⟩,
      ⟨first, observed, by
        rw [if_pos empty]
        exact ⟨events, rfl, ⟨full, facts.pc, facts.live, live, fork.observations_eq⟩⟩⟩⟩
    · rw [List.length_append, fork.event_count]
      change first.length + 3 ≤ _
      omega
    · rw [mem]
      apply facts.frame p a b
      rw [show macControl (macWorkspace call.cpu) = macTailBuffer call.cpu + 16#64 by
        simp [macControl, macTailBuffer, BitVec.add_assoc], copy_offset_distance _ _ 16 (by omega)]
      omega
  · have positive := Nat.pos_of_ne_zero empty
    obtain ⟨ready, setupEvents, setup, setupCost, state, setupTrace⟩ := mac_prepare_tail call prior facts positive
    obtain ⟨out, events, run, bound, final, callTrace⟩ := mac_tail_call call setup facts state positive
    refine ⟨out, first ++ setupEvents ++ events, run, ?_, final, ⟨first, observed, by rw [if_neg empty]; exact ⟨setupEvents, events, rfl, setupTrace, callTrace⟩⟩⟩
    rw [List.length_append, List.length_append]
    omega

end Crypto.Poly1305.X86_64
