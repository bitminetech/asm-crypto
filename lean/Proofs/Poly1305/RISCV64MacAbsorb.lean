import Proofs.Poly1305.RISCV64MacInit
import Proofs.Poly1305.RISCV64BlocksEqual

namespace Crypto.Poly1305.RISCV64

open Crypto.RISCV64 (CPU Access Reg)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside writeWords_word read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_read caller_region_contains_offset caller_outside_delta address_delta read8_of_cell)
open Crypto.HMACSHA256 (copy_offset_distance)
open Crypto.Baseline (Region)

def macFullLength (n : Nat) : Nat := n / 16 * 16

def macLow {base : Word} (call : MacInvocation base) : Nat := (initWord (macKeyWords call) 3).toNat
def macHigh {base : Word} (call : MacInvocation base) : Nat := (initWord (macKeyWords call) 4).toNat

theorem fullLength_mask (n : Word) : n &&& (-16#64) = BitVec.ofNat 64 (macFullLength n.toNat) := by
  have mask : n &&& (-16#64) = n >>> (4 : Nat) <<< (4 : Nat) := by bv_kernel
  rw [mask, ← BitVec.toNat_inj, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, macFullLength]

theorem remainder_mask (n : Word) : (n &&& 15#64).toNat = n.toNat % 16 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod n.toNat 4

theorem length_fits {base : Word} (call : MacInvocation base) : call.message.bytes.size < 2 ^ 64 := by
  have extent := call.messageExtent
  change (call.cpu.reg 11#5).toNat + call.message.size ≤ 2 ^ 64 at extent
  obtain ⟨_, _, _, _⟩ := call.layout
  omega

theorem payload_extent {base : Word} (call : MacInvocation base) :
    (macPayloadRegion call.cpu call.message).Valid := by
  have extent := call.messageExtent
  change (call.cpu.reg 11#5).toNat + call.message.size ≤ 2 ^ 64 at extent
  obtain ⟨_, _, _, limit⟩ := call.layout
  change (call.cpu.reg 11#5 + BitVec.ofNat 64 call.message.offset).toNat + call.message.bytes.size ≤ 2 ^ 64
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have reduced := Nat.mod_le call.message.offset (2 ^ 64)
  have sum := Nat.mod_le ((call.cpu.reg 11#5).toNat + call.message.offset % (2 ^ 64)) (2 ^ 64)
  omega

theorem payload_aligned {base : Word} (call : MacInvocation base) :
    (macPayloadRegion call.cpu call.message).base.toNat % 8 = 0 := by
  change (call.cpu.reg 11#5 + BitVec.ofNat 64 call.message.offset).toNat % 8 = 0
  refine aligned_add _ _ call.messageAlign ?_
  rw [BitVec.toNat_ofNat]
  have offset := call.layout.2.1
  omega

theorem payload_member {base : Word} (call : MacInvocation base) (i : Nat)
    (hi : i < call.message.bytes.size) :
    (macMessageRegion call.cpu call.message).Contains ((macPayloadRegion call.cpu call.message).base + BitVec.ofNat 64 i) := by
  change (macMessageRegion call.cpu call.message).Contains
    (call.cpu.reg 11#5 + BitVec.ofNat 64 call.message.offset + BitVec.ofNat 64 i)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply caller_region_contains_offset _ call.messageExtent
  change call.message.offset + i < call.message.size
  have := call.layout.2.2.2
  omega

theorem payload_away {base : Word} (call : MacInvocation base) (i : Nat) (hi : i < call.message.bytes.size) :
    240 ≤ ((macPayloadRegion call.cpu call.message).base + BitVec.ofNat 64 i - (macStackRegion call.cpu).base).toNat :=
  caller_outside_delta _ call.stackExtent _ (fun hit => call.stackMessage _ ⟨hit, payload_member call i hi⟩)

theorem mac_initialized_frame {base : Word} (call : MacInvocation base) (p : Word)
    (outside : 240 ≤ (p - (macStackRegion call.cpu).base).toNat) :
    (macInitialMemory call).cells p = call.cpu.mem.cells p := by
  rw [macInitialMemory, initStateMemory_frame]
  · exact mac_frame_outside _ _ outside
  · rw [mac_workspace, copy_offset_distance _ _ 32 (by omega)]
    omega

theorem mac_initial_payload {base : Word} (call : MacInvocation base) :
    messageAt (macInitialMemory call) (macPayloadRegion call.cpu call.message).base call.message.bytes.size =
      call.message.bytes := by
  apply ByteArray.ext
  apply Array.ext
  · exact messageAt_size _ _ _
  · intro i h1 h2
    change (messageAt (macInitialMemory call) (macPayloadRegion call.cpu call.message).base call.message.bytes.size)[i]'h1 =
      call.message.bytes[i]'h2
    rw [messageAt_get, read8_of_cell _ (mac_initialized_frame call _ (payload_away call i h2))]
    change UInt8.ofBitVec (call.cpu.mem.read8
      (call.cpu.reg 11#5 + BitVec.ofNat 64 call.message.offset + BitVec.ofNat 64 i)) = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have read := call.encoded.bytes ⟨i, h2⟩
    change call.cpu.mem.read8 (call.cpu.reg 11#5 + BitVec.ofNat 64 (call.message.offset + i)) = _ at read
    rw [read, getElem!_pos call.message.bytes i h2]

theorem mac_full_args_data (s : CPU) :
    dataEvents macFullArgs s = [.write (macControl (s.reg 2#5)) .double, .write (macControl (s.reg 2#5) + 8#64) .double] := by
  simp (config := {decide := true}) [dataEvents, macFullArgs, macControlArgs, macControl, scalar, Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses,
    Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, BitVec.add_assoc]

def macFullControl {base : Word} (call : MacInvocation base) : Word := macControl (macWorkspace call.cpu)

def macFullWord {base : Word} (call : MacInvocation base) (i : Nat) : Word :=
  if i = 0 then BitVec.ofNat 64 call.message.bytes.size &&& (-16#64) else 1#64

def macFullMemory {base : Word} (call : MacInvocation base) : Arm64.Memory :=
  writeWords (macInitialMemory call) (macFullControl call) (macFullWord call) 2

theorem mac_control_address {base : Word} (call : MacInvocation base) :
    macFullControl call = (macStackRegion call.cpu).base + 112#64 := by
  simp [macFullControl, macControl, mac_workspace, BitVec.add_assoc]

theorem macFull_after_control {base : Word} (call : MacInvocation base) (p : Word)
    (outside : 128 ≤ (p - (macStackRegion call.cpu).base).toNat) :
    (macFullMemory call).cells p = (macInitialMemory call).cells p := by
  unfold macFullMemory
  apply writeWords_outside
  rw [mac_control_address, copy_offset_distance _ _ 112 (by omega)]
  omega

theorem macFull_workspace_frame {base : Word} (call : MacInvocation base) (i : Nat) (hi : i < 64) :
    let p := macWorkspace call.cpu + BitVec.ofNat 64 i
    (macFullMemory call).cells p = (macInitialMemory call).cells p := by
  dsimp only
  unfold macFullMemory
  apply writeWords_outside
  rw [macFullControl, macControl, ← BitVec.sub_sub, address_delta, BitVec.toNat_sub]
  change 16 ≤ (2 ^ 64 - 80 + i % (2 ^ 64)) % (2 ^ 64)
  rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  omega

theorem mac_stack_aligned {base : Word} (call : MacInvocation base) :
    ((macStackRegion call.cpu).base).toNat % 8 = 0 := by
  have stack := call.stackAlign
  change (call.cpu.reg 2#5 - 240#64).toNat % 8 = 0
  rw [BitVec.toNat_sub]
  change (2 ^ 64 - 240 + (call.cpu.reg 2#5).toNat) % 2 ^ 64 % 8 = 0
  omega

private theorem work_separated (call : CPU) (i : Nat) (small : i < 6) (a b : Fin 8) :
    macWorkspace call + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 a.val ≠
      (macStackRegion call).base + 16#64 + BitVec.ofNat 64 b.val := by
  rw [mac_workspace, BitVec.add_assoc, ← BitVec.ofNat_add]
  intro eq
  have eq' := congrArg (fun p => (p - (macStackRegion call).base).toNat) eq
  simp only [BitVec.add_assoc, address_delta, BitVec.toNat_add, BitVec.toNat_ofNat] at eq'
  have := a.isLt
  have := b.isLt
  omega

structure MacFullResult (base : Word) (call : MacInvocation base) (out : CPU) : Prop where
  pc : out.pc = resume base .macFull
  stack : out.reg 2#5 = macWorkspace call.cpu
  target : out.reg 19#5 = (macTagRegion call.cpu).base
  source : out.reg 18#5 = (macPayloadRegion call.cpu call.message).base
  count : out.reg 20#5 = BitVec.ofNat 64 call.message.bytes.size
  accumulator : stateAccumulator out.mem (macWorkspace call.cpu) = nativeAbsorb (macLow call) (macHigh call) 0
    (messageChunks (call.message.bytes.extract 0 (macFullLength call.message.bytes.size))) true
  reduced : stateAccumulator out.mem (macWorkspace call.cpu) < 4 * radix ^ 2 + radix
  frame : ∀ p, 24 ≤ (p - (macStackRegion call.cpu).base).toNat → 24 ≤ (p - macWorkspace call.cpu).toNat →
    out.mem.cells p = (macFullMemory call).cells p

structure MacFullTrace {base : Word} (call : MacInvocation base) (events : List (List Access)) : Prop where
  trace :
    ∃ s first last out, MacInitialized base call s ∧ MacInitTrace call first ∧
      let ready := execute macFullArgs s
      let inside := enteredCall base .macFull ready
      inside.reg 10#5 = macWorkspace call.cpu ∧ inside.reg 11#5 = (macPayloadRegion call.cpu call.message).base ∧
      inside.reg 12#5 = macFullControl call ∧
      blocksCountWord inside = BitVec.ofNat 64 (macFullLength call.message.bytes.size) ∧
      ready.pc = callPC base .macFull ∧
      BlocksEntry inside true ∧
      BlocksReplay (routineAddress base .absorb) inside (blocksPath (blocksInputCount inside)) last out ∧
      events = first ++ observations macFullArgs s ++ (callInstruction .macFull).accesses ready :: last

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem mac_absorb_full {base : Word} (call : MacInvocation base) :
    ∃ out events, LinkedReplay macRoutines base call.cpu events out ∧
      events.length ≤ 157 + 160 * macFullLength call.message.bytes.size ∧ MacFullResult base call out ∧ MacFullTrace call events := by
  obtain ⟨s, first, prior, firstLen, facts, firstTrace⟩ := mac_initialize call
  let ready := execute macFullArgs s
  let label := CallLabel.macFull
  let entered := enteredCall base label ready
  have member : CallRoutine.authenticate ∈ macRoutines := by simp [macRoutines]
  have macCode := call.code .authenticate member
  have macGrants := call.codeGrants .authenticate member
  have data : DataGrants macFullArgs s := by
    apply data_grants_of_events
    intro a member
    rw [mac_full_args_data] at member
    rcases List.mem_cons.mp member with rfl | member
    · simp only [Access.permitted, Crypto.RISCV64.Width.bytes, beq_iff_eq, Bool.and_eq_true]
      have spAligned : (s.reg 2#5).toNat % 8 = 0 := by rw [facts.stack]; exact mac_workspace_aligned call
      refine ⟨aligned_add _ _ spAligned (by decide), ?_⟩
      rw [facts.stack, ← show macFullControl call = macControl (macWorkspace call.cpu) from rfl, mac_control_address, prior.write_grant]
      exact call.stack_canWrite 112 8 (by decide)
    · have eq := List.mem_singleton.mp member
      subst a
      simp only [Access.permitted, Crypto.RISCV64.Width.bytes, beq_iff_eq, Bool.and_eq_true]
      have spAligned : (s.reg 2#5).toNat % 8 = 0 := by rw [facts.stack]; exact mac_workspace_aligned call
      refine ⟨aligned_add _ _ (aligned_add _ _ spAligned (by decide)) (by decide), ?_⟩
      rw [facts.stack, ← show macFullControl call = macControl (macWorkspace call.cpu) from rfl, mac_control_address,
        BitVec.add_assoc, prior.write_grant]
      exact call.stack_canWrite 120 8 (by decide)
  have pc : s.pc = routineAddress base .authenticate + 0x34#64 := by
    rw [facts.pc, resume, callPC, BitVec.add_assoc]
    rfl
  obtain ⟨setup, prep, fragment⟩ := prior.fragment member mac_fragments_checked.2.1 pc macCode macGrants data
  obtain ⟨mem, next, sp, arg0, arg1, arg2, p18, p19, p20⟩ := mac_full_args_effect s
  have atCall : ready.pc = callPC base label := by
    rw [next, pc, BitVec.add_assoc]
    rfl
  have spends : CallRoutine.absorb ∈ macRoutines := by simp [macRoutines]
  have site := prep.callReady label atCall call.code call.codeGrants member spends
  have h0 : entered.reg 10#5 = macWorkspace call.cpu :=
    (enteredCall_reg base label ready 10#5 (by decide)).trans (arg0.trans facts.stack)
  have h1 : entered.reg 11#5 = (macPayloadRegion call.cpu call.message).base :=
    (enteredCall_reg base label ready 11#5 (by decide)).trans (arg1.trans facts.source)
  have controlPtr : entered.reg 12#5 = macFullControl call := by
    rw [enteredCall_reg base label ready 12#5 (by decide), arg2, facts.stack]
    rfl
  have memory : entered.mem = macFullMemory call := by
    rw [show entered.mem = ready.mem from rfl, mem, macFullMemory, facts.stack, facts.memory, facts.count]
    rfl
  have countWord : blocksCountWord entered = BitVec.ofNat 64 (macFullLength call.message.bytes.size) := by
    unfold blocksCountWord
    rw [controlPtr, memory]
    have word : (macFullMemory call).read64 (macFullControl call) = macFullWord call 0 := by
      simpa [macFullMemory] using writeWords_word (macInitialMemory call) (macFullControl call) (macFullWord call)
        2 0 (by decide) (by decide)
    rw [word, macFullWord, if_pos rfl, fullLength_mask, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (length_fits call)]
  have h2 : blocksInputCount entered = macFullLength call.message.bytes.size := by
    unfold blocksInputCount
    rw [countWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
      (Nat.lt_of_le_of_lt (show macFullLength call.message.bytes.size ≤ call.message.bytes.size from
        Nat.div_mul_le_self _ _) (length_fits call))]
  have h3 : blocksPadWord entered = 1#64 := by
    unfold blocksPadWord
    rw [controlPtr, memory]
    exact writeWords_word _ _ _ 2 1 (by decide) (by decide)
  have before : entered.mem = ready.mem := rfl
  have floor : stackFloor entered = (macStackRegion call.cpu).base := by
    rw [stackFloor, enteredCall_reg base label ready 2#5 (by decide), sp, facts.stack, mac_workspace, BitVec.add_sub_cancel]
  have words (i : Nat) (hi : i < 8) : limb entered i = initWord (macKeyWords call) i := by
    rw [limb, memory, h0]
    trans (macInitialMemory call).read64 (macWorkspace call.cpu + BitVec.ofNat 64 (8 * i))
    · apply read64_eq_of_cells
      intro j
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact macFull_workspace_frame call (8 * i + j.val) (by have := j.isLt; omega)
    · unfold macInitialMemory
      exact initStateMemory_limb _ _ _ i hi
  have zero : stateAccumulator entered.mem (entered.reg 10#5) = 0 := by
    rw [stateAccumulator, show entered.mem.read64 (entered.reg 10#5) = 0#64 by simpa [limb, initWord] using words 0 (by decide),
      show entered.mem.read64 (entered.reg 10#5 + 8#64) = 0#64 by simpa [limb, initWord] using words 1 (by decide),
      show entered.mem.read64 (entered.reg 10#5 + 16#64) = 0#64 by simpa [limb, initWord] using words 2 (by decide)]
    rfl
  have entry : BlocksEntry entered true := by
    refine ⟨?_, ?_, h3, by rw [zero]; decide, ?_, ?_, ?_, ?_⟩
    · intro i hi a b
      rw [floor, h0]
      exact work_separated _ i hi a b
    · intro i hi
      rw [h1, floor]
      rw [h2] at hi
      exact (by decide : 24 ≤ 240).trans (payload_away call i (hi.trans_le (Nat.div_mul_le_self _ _)))
    · rw [words 3 (by decide)]; exact clampLow_lt _
    · rw [words 4 (by decide)]; exact clampHigh_lt _
    · rw [words 4 (by decide)]; exact clampHigh_divisible _
    · rw [words 5 (by decide), words 4 (by decide)]; exact clampHigh_scaled _
  have access : BlocksGrants entered := by
    refine ⟨by rw [floor]; exact mac_stack_aligned call, by rw [h0]; exact mac_workspace_aligned call,
      by rw [h1]; exact payload_aligned call, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [controlPtr, macFullControl, macControl]
      exact aligned_add _ _ (mac_workspace_aligned call) (by decide)
    · rw [controlPtr, before, mac_control_address]
      exact prep.read_grant _ _ (call.stack_canRead 112 8 (by decide))
    · rw [controlPtr, before, mac_control_address, BitVec.add_assoc]
      exact prep.read_grant _ _ (call.stack_canRead 120 8 (by decide))
    · intro i n fit
      rw [floor, before]
      exact prep.read_grant _ _ (call.stack_canRead i n (by omega))
    · intro i n fit
      rw [floor, before, prep.write_grant]
      exact call.stack_canWrite i n (by omega)
    · intro i n fit
      rw [h1, before]
      rw [h2] at fit
      exact prep.read_grant _ _ (caller_region_read _ _ (payload_extent call) call.payloadRead i n
        (fit.trans (Nat.div_mul_le_self _ _)))
    · intro i hi
      rw [h0, before, mac_workspace, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact prep.read_grant _ _ (call.stack_canRead (32 + 8 * i) 8 (by omega))
    · intro i hi
      rw [h0, before, mac_workspace, BitVec.add_assoc, ← BitVec.ofNat_add, prep.write_grant]
      exact call.stack_canWrite (32 + 8 * i) 8 (by omega)
  have img : BlocksCode (routineAddress base .absorb) entered := by
    obtain ⟨align, rights⟩ := (prep.keeps_code (call.codeGrants .absorb spends) (call.code .absorb spends)).1
    exact ⟨align, before.symm ▸ rights⟩
  obtain ⟨last, callRun, serial, body⟩ := blocks_call label ready site rfl member spends true entry img access
  let final := execute (blocksPath (blocksInputCount entered)) entered
  have preserve (r : Reg) (ok : r ∉ blocksClobbered) (nlink : r ≠ 1#5) : final.reg r = ready.reg r :=
    (blocks_replay_keeps body r ok).trans (enteredCall_reg base label ready r nlink)
  have source : messageAt entered.mem (entered.reg 11#5) (blocksInputCount entered) =
      call.message.bytes.extract 0 (macFullLength call.message.bytes.size) := by
    rw [h1, h2, memory]
    trans messageAt (macInitialMemory call) (macPayloadRegion call.cpu call.message).base (macFullLength call.message.bytes.size)
    · apply messageAt_congr
      intro i inside
      apply read8_of_cell
      exact macFull_after_control call _ (by
        have := payload_away call i (inside.trans_le (Nat.div_mul_le_self _ _))
        omega)
    rw [← mac_initial_payload call, messageAt_extract, messageAt_size]
    rw [Nat.min_eq_left (show macFullLength call.message.bytes.size ≤ call.message.bytes.size from Nat.div_mul_le_self _ _),
      Nat.sub_zero, BitVec.add_zero]
  have value := serial.exactAccumulator
  change stateAccumulator final.mem (entered.reg 10#5) = _ at value
  rw [source, zero, h0, words 3 (by decide), words 4 (by decide)] at value
  refine ⟨final, (first ++ setup) ++ last, prep.append callRun.replay, ?_,
    ⟨callRun.returns, callRun.stack.trans (sp.trans facts.stack),
      (preserve 19#5 (by decide +kernel) (by decide)).trans (p19.trans facts.target),
      (preserve 18#5 (by decide +kernel) (by decide)).trans (p18.trans facts.source),
      (preserve 20#5 (by decide +kernel) (by decide)).trans (p20.trans facts.count), value, ?_, ?_⟩, ?_⟩
  · have bound := body.event_count.trans_le (blocks_path_length entered)
    change last.tail.length ≤ 160 * blocksInputCount entered + 17 at bound
    rw [h2] at bound
    rw [List.length_append, List.length_append, firstLen, fragment.event_count]
    have exactSetup : macFullArgs.length = 7 := by decide
    rw [exactSetup]
    cases last <;> simp only [List.tail_nil, List.tail_cons, List.length_nil, List.length_cons] at bound ⊢ <;> omega
  · rw [← h0]
    exact serial.reduced
  · intro p a b
    have same := serial.frame p (by rwa [floor]) (by rwa [h0])
    rwa [memory] at same
  · refine ⟨⟨s, first, last.tail, final, facts, firstTrace, h0, h1, controlPtr, countWord, atCall, entry, body, ?_⟩⟩
    exact congrArg₂ List.append (congrArg (first ++ ·) fragment.observations_eq) callRun.observation

end Crypto.Poly1305.RISCV64
