import Proofs.Poly1305.RISCV64MacTailCall
import Proofs.Poly1305.Composition

namespace Crypto.Poly1305.RISCV64

open Crypto.RISCV64 (CPU Reg Access Width)
open Crypto.ARM64.Imported (address_delta caller_region_read caller_region_write)
open Crypto.HMACSHA256 (copy_offset_distance)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots frameSlot frameSlot_index frameSlot_mem)
open Crypto.ChaCha20 (readBytes)
open EthLib.Cryptography.ChaCha20Poly1305 (poly1305)

private theorem mac_emit_key {base : Word} (call : MacInvocation base) (s : CPU)
    (state : MacAbsorbed base call s) (i : Nat) (lo : 3 ≤ i) (hi : i < 8) :
    s.mem.read64 (macWorkspace call.cpu + BitVec.ofNat 64 (8 * i)) = initWord (macKeyWords call) i := by
  rw [← initStateMemory_limb (macFrame call.cpu) (macWorkspace call.cpu) (macKeyWords call) i hi]
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have lane := j.isLt
  apply state.frame
  · rw [mac_workspace, BitVec.add_assoc, address_delta]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  · rw [address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [macTailBuffer, Crypto.ARM64.Imported.bv_add_sub_add_left]
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega

structure MacTagReady (base : Word) (call : MacInvocation base) (out : CPU) : Prop where
  pc : out.pc = routineAddress base .authenticate + 0x8a#64
  stack : out.reg 2#5 = macWorkspace call.cpu
  tag : readBytes out.mem (macTagRegion call.cpu).base 16 = poly1305 call.key call.message.bytes
  frame : ∀ p, 16 ≤ (p - (macTagRegion call.cpu).base).toNat →
    24 ≤ (p - (macStackRegion call.cpu).base).toNat → 24 ≤ (p - macWorkspace call.cpu).toNat →
    16 ≤ (p - macTailBuffer call.cpu).toNat → out.mem.cells p = (macInitialMemory call).cells p

structure MacEmitTrace {base : Word} (call : MacInvocation base) (events : List (List Access)) : Prop where
  trace :
    ∃ s first last out, MacAbsorbed base call s ∧ MacAbsorbedTrace call first ∧
      let ready := execute macEmitArgs s
      let inside := enteredCall base .macEmit ready
      inside.reg 10#5 = macWorkspace call.cpu ∧ inside.reg 11#5 = (macTagRegion call.cpu).base ∧
      ready.pc = callPC base .macEmit ∧
      Replay emitInstructions (routineAddress base .emit) inside emitProgram last out ∧
      events = first ++ observations macEmitArgs s ++ (callInstruction .macEmit).accesses ready :: last

attribute [local irreducible] execute

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
theorem mac_emit_tag {base : Word} (call : MacInvocation base) :
    ∃ out events, LinkedReplay macRoutines base call.cpu events out ∧
      events.length ≤ 2860 + 160 * macFullLength call.message.bytes.size ∧ MacTagReady base call out ∧
      MacEmitTrace call events := by
  obtain ⟨s, first, prior, bound, ready, firstTrace⟩ := mac_absorb_all call
  let label := CallLabel.macEmit
  let before := execute macEmitArgs s
  let called := enteredCall base label before
  obtain ⟨mem, pc, sp, state, tag⟩ := mac_emit_args_effect s
  have member : label.caller ∈ macRoutines := by simp [label, CallLabel.caller, macRoutines]
  have target : label.callee ∈ macRoutines := by simp [label, CallLabel.callee, macRoutines]
  have grants : DataGrants macEmitArgs s := by apply data_grants_of_events; change ∀ a ∈ ([] : List Access), _; simp
  obtain ⟨setup, prep, setupReplay⟩ := prior.fragment (r := .authenticate) member mac_fragments_checked.2.2.2.2.2.2.1
    ready.pc (call.code _ member) (call.codeGrants _ member) grants
  have atCall : before.pc = callPC base label := by
    rw [pc, ready.pc, BitVec.add_assoc]
    rfl
  have site := prep.callReady label atCall call.code call.codeGrants member target
  have a : called.reg 10#5 = macWorkspace call.cpu := (enteredCall_reg _ _ _ _ (by decide)).trans (state.trans ready.sp)
  have b : called.reg 11#5 = (macTagRegion call.cpu).base := (enteredCall_reg _ _ _ _ (by decide)).trans (tag.trans ready.target)
  have start : called.mem = before.mem := rfl
  have code := (prep.keeps_code (call.codeGrants _ target) (call.code _ target)).1
  have entry : LeafGrants emitImage (routineAddress base .emit) called := by
    refine ⟨code.align, start.symm ▸ code.executable, ?_, ?_, ?_, ?_⟩
    · change called.mem.canRead (called.reg 10#5) 64 = true
      rw [a, start, mac_workspace]
      exact prep.read_grant _ _ (call.stack_canRead 32 64 (by decide))
    · change (called.reg 10#5).toNat % 8 = 0
      rw [a]
      exact mac_workspace_aligned call
    · change (called.reg 11#5).toNat % 8 = 0
      rw [b]
      exact call.tagAlign
    · change called.mem.canWrite (called.reg 11#5) 16 = true
      rw [b, start, prep.write_grant]
      simpa only [BitVec.add_zero] using caller_region_write _ _ call.tagExtent call.tagWrite 0 16 (by change 0 + 16 ≤ 16; decide)
  have small : stateAccumulator before.mem (before.reg 10#5) < 2 * modulus := by
    rw [state, ready.sp, mem]
    exact ready.reduced.trans_le (by decide)
  obtain ⟨events, run, wrote, frame, body⟩ := emit_call label before site rfl member target entry small
  let out := execute emitProgram called
  have formula := wrote
  rw [state, tag, mem, ready.sp, ready.target, ready.accumulator] at formula
  have rKey : macLow call + radix * macHigh call = EthLib.Cryptography.ChaCha20Poly1305.clampR call.key := by
    have facts := readKeyWords_clamp call.cpu.mem (macKeyRegion call.cpu).base
    rw [call.keyEncoding] at facts
    exact facts
  have addend : stateAddend s.mem (macWorkspace call.cpu) = keyAddend call.key := by
    have low : s.mem.read64 (macWorkspace call.cpu + 48#64) = initWord (macKeyWords call) 6 :=
      mac_emit_key call s ready 6 (by decide) (by decide)
    have high : s.mem.read64 (macWorkspace call.cpu + 56#64) = initWord (macKeyWords call) 7 :=
      mac_emit_key call s ready 7 (by decide) (by decide)
    rw [stateAddend, low, high]
    have eq := readKeyWords_addend call.cpu.mem (macKeyRegion call.cpu).base
    rw [call.keyEncoding] at eq
    exact eq
  have clamped : macHigh call % 4 = 0 := clampHigh_divisible _
  have proof := formula.trans (mac_tag call.key call.message.bytes _ _ _ rKey clamped addend)
  refine ⟨out, first ++ setup ++ events, prep.append run.replay, ?_,
    ⟨?_, run.stack.trans (sp.trans ready.sp), proof, ?_⟩, ?_⟩
  · have bodyLen := body.event_count
    rw [List.length_append, List.length_append, setupReplay.event_count]
    have n : emitProgram.length ≤ 26 := by decide +kernel
    have m : macEmitArgs.length = 2 := by decide
    rw [m]
    cases events <;> simp only [List.tail_nil, List.tail_cons, List.length_nil, List.length_cons] at bodyLen ⊢ <;> omega
  · rw [show out.pc = resume base label from run.returns, resume, callPC, BitVec.add_assoc]
    rfl
  · intro p outside a b c
    have correct := frame p (by rwa [tag, ready.target])
    rw [mem] at correct
    exact correct.trans (ready.frame p a b c)
  · refine ⟨⟨s, first, events.tail, out, ready, firstTrace, a, b, atCall, body, ?_⟩⟩
    exact congrArg₂ List.append (congrArg (first ++ ·) setupReplay.observations_eq) run.observation

theorem caller_return_events (locals : Nat) (s : CPU) :
    dataEvents (callerLeave locals) s = frameSlots.map (fun slot => .read (frameSlotAddress locals s slot) .double) := by
  have trace (slots : List FrameSlot) (t : CPU) (keeps : ∀ slot ∈ slots, slot.register ≠ 2#5) :
      dataEvents (slots.map (fun slot => scalar (.load .double slot.register 2#5 (savedOffset locals slot)) 2) ++
        [scalar (.addi 2#5 2#5 (BitVec.ofNat 64 (locals + 112))) 2, scalar .ret 2]) t =
      slots.map (fun slot => .read (frameSlotAddress locals t slot) .double) := by
    induction slots generalizing t with
    | nil => rfl
    | cons slot rest ih =>
      let next := reloadSlot locals t slot
      have stack : next.reg 2#5 = t.reg 2#5 := by
        change ((t.advance 2).put slot.register (t.mem.read64 (frameSlotAddress locals t slot))).reg 2#5 = _
        rw [Crypto.RISCV64.reg_put, if_neg (by decide : (2#5 : Reg) ≠ 0),
          if_neg (Ne.symm (keeps _ List.mem_cons_self)), Crypto.RISCV64.reg_advance]
      change .read (frameSlotAddress locals t slot) .double ::
        dataEvents ((rest.map (fun slot => scalar (.load .double slot.register 2#5 (savedOffset locals slot)) 2)) ++
          [scalar (.addi 2#5 2#5 (BitVec.ofNat 64 (locals + 112))) 2, scalar .ret 2]) next = _
      rw [ih next (fun q h => keeps q (List.mem_cons_of_mem _ h))]
      simp only [frameSlotAddress, stack, List.map_cons]
  exact trace _ _ (fun slot h => (frame_slot_registers slot h).2)

structure MacSerial {base : Word} (call : MacInvocation base) (out : CPU) : Prop where
  status : out.reg 10#5 = 0#64
  returns : out.pc = call.cpu.reg 1#5
  stack : out.reg 2#5 = call.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = call.cpu.reg (frameSlot i.val).register
  tag : readBytes out.mem (macTagRegion call.cpu).base 16 = poly1305 call.key call.message.bytes
  frame : ∀ p, 224 ≤ (p - (macStackRegion call.cpu).base).toNat →
    16 ≤ (p - (macTagRegion call.cpu).base).toNat → out.mem.cells p = call.cpu.mem.cells p

structure MacTrace {base : Word} (call : MacInvocation base) (events : List (List Access)) : Prop where
  trace : ∃ s first, MacTagReady base call s ∧ MacEmitTrace call first ∧
    (execute macSuccess s).pc = routineAddress base .authenticate + 0x8c#64 ∧
    (execute macSuccess s).reg 2#5 = macWorkspace call.cpu ∧
    events = first ++ observations macSuccess s ++ observations (callerLeave 80) (execute macSuccess s)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 11500000 in
theorem mac_serial {base : Word} (call : MacInvocation base) :
    ∃ out events, LinkedReplay macRoutines base call.cpu events out ∧
      events.length ≤ 2876 + 160 * macFullLength call.message.bytes.size ∧ MacSerial call out ∧ MacTrace call events := by
  obtain ⟨s, first, prior, bound, shape, firstTrace⟩ := mac_emit_tag call
  let ready := execute macSuccess s
  have step : ready = (s.advance 2).put 10#5 0#64 := by
    simp only [ready, macSuccess, execute, List.foldl_cons, List.foldl_nil, scalar, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step]
    rw [show s.reg 0#5 = 0#64 from Crypto.RISCV64.reg_zero s, BitVec.zero_add]
  have member : CallRoutine.authenticate ∈ macRoutines := by simp [macRoutines]
  have load := call.code _ member
  have code := call.codeGrants _ member
  have zero : DataGrants macSuccess s := by apply data_grants_of_events; change ∀ a ∈ ([] : List Access), _; simp
  obtain ⟨setup, front, finishStatus⟩ := prior.fragment member mac_fragments_checked.2.2.2.2.2.2.2 shape.pc load code zero
  have pc : ready.pc = routineAddress base .authenticate + 0x8c#64 := by
    rw [step]
    change s.pc + 2#64 = _
    rw [shape.pc, BitVec.add_assoc]
    rfl
  have mem : ready.mem = s.mem := by rw [step]; rfl
  have sp : ready.reg 2#5 = macWorkspace call.cpu := by
    rw [step, Crypto.RISCV64.reg_put, if_neg (by decide : (2#5 : Reg) ≠ 0),
      if_neg (by decide : (2#5 : Reg) ≠ 10#5), Crypto.RISCV64.reg_advance, shape.stack]
  have wins : ready.reg 10#5 = 0#64 := by rw [step, Crypto.RISCV64.reg_put]; rfl
  have atSaved (i : Nat) :
      ready.reg 2#5 + BitVec.ofNat 64 (80 + 8 * i) = (macStackRegion call.cpu).base + BitVec.ofNat 64 (112 + 8 * i) := by
    rw [sp, mac_workspace, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    omega
  have slots : ∀ slot ∈ frameSlots, slot.index < 13 := by decide +kernel
  have grant : DataGrants (callerLeave 80) ready := by
    apply data_grants_of_events
    rw [caller_return_events]
    intro a present
    obtain ⟨slot, membership, rfl⟩ := List.mem_map.mp present
    rw [frameSlotAddress, savedOffset, atSaved]
    have fits := slots slot membership
    have aligned : ((macStackRegion call.cpu).base + BitVec.ofNat 64 (112 + 8 * slot.index)).toNat % 8 = 0 :=
      aligned_add _ _ (mac_stack_aligned call) (by rw [BitVec.toNat_ofNat]; omega)
    simp only [Access.permitted, Width.bytes, beq_iff_eq, Bool.and_eq_true]
    exact ⟨aligned, front.read_grant _ _ (call.stack_canRead _ 8 (by omega))⟩
  obtain ⟨last, run, epilogue⟩ := front.fragment member caller_frames_checked.2.1 pc load code grant
  let out := execute (callerLeave 80) ready
  have finalMem : out.mem = s.mem := (caller_return_memory _ _).trans mem
  have saved (i : Fin 13) : ready.mem.read64 (ready.reg 2#5 + BitVec.ofNat 64 (80 + 8 * i.val)) =
      call.cpu.reg (frameSlot i.val).register := by
    rw [mem, atSaved]
    let hp (j : Fin 8) : Word :=
      (macStackRegion call.cpu).base + BitVec.ofNat 64 (112 + 8 * i.val + j.val)
    have slotBytes (j : Fin 8) : s.mem.cells (hp j) = (macFrame call.cpu).cells (hp j) := by
      have di : j.val < 8 := j.isLt
      have ri := i.isLt
      have distance : ((hp j) - (macStackRegion call.cpu).base).toNat = 112 + 8 * i.val + j.val := by
        dsimp only [hp]
        rw [address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have up : 24 ≤ (hp j - macWorkspace call.cpu).toNat := by
        rw [mac_workspace, copy_offset_distance _ _ 32 (by omega)]
        omega
      have tail : 16 ≤ (hp j - macTailBuffer call.cpu).toNat := by
        rw [mac_tail_address, copy_offset_distance _ _ 96 (by omega)]
        omega
      have tag : 16 ≤ (hp j - (macTagRegion call.cpu).base).toNat := by
        apply Crypto.ARM64.Imported.caller_outside_delta _ call.tagExtent
        intro overlap
        exact call.stackTag (hp j) ⟨Crypto.ARM64.Imported.caller_region_contains_offset _ call.stackExtent
          (112 + 8 * i.val + j.val) (by change 112 + 8 * i.val + j.val < 224; omega), overlap⟩
      have outside : 64 ≤ (hp j - macWorkspace call.cpu).toNat := by
        rw [mac_workspace, copy_offset_distance _ _ 32 (by omega)]
        omega
      rw [shape.frame _ tag (by omega) up tail, macInitialMemory, initStateMemory_frame _ _ _ _ outside]
    rw [← show savedBase call.cpu + BitVec.ofNat 64 (8 * i.val) =
      (macStackRegion call.cpu).base + BitVec.ofNat 64 (112 + 8 * i.val) by
        rw [mac_saved_base, BitVec.add_assoc, ← BitVec.ofNat_add]]
    have frameValue : (macFrame call.cpu).read64 (savedBase call.cpu + BitVec.ofNat 64 (8 * i.val)) =
        call.cpu.reg (frameSlot i.val).register := writeWords_word _ _ _ 13 i.val i.isLt (by decide)
    refine (read64_eq_of_cells _ (fun j => ?_)).trans frameValue
    rw [mac_saved_base, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.add_assoc]
    exact slotBytes j
  refine ⟨out, first ++ setup ++ last, run, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [List.length_append, List.length_append, finishStatus.event_count, epilogue.event_count]
    change first.length + 1 + 15 ≤ _
    omega
  · have noChange : ∀ op ∈ callerLeave 80, op.target ≠ some 10#5 := by
      have yes : (callerLeave 80).all (fun op => op.target != some 10#5) = true := by decide +kernel
      intro op found
      exact bne_iff_ne.mp (List.all_eq_true.mp yes op found)
    exact (epilogue.keeps_register _ noChange).trans wins
  · rw [caller_return_pc]
    exact (congrArg (· &&& ~~~(1#64)) (saved ⟨0, by decide⟩)).trans (align_link _ call.returnAlign)
  · rw [caller_return_stack, sp, macWorkspace, reservedStack, BitVec.sub_add_cancel]
  · intro i
    rw [caller_return_slot _ _ _ (frameSlot_mem i), frameSlotAddress, savedOffset, frameSlot_index]
    exact saved i
  · rw [finalMem]
    exact shape.tag
  · intro p away tag
    rw [finalMem]
    have a : 24 ≤ (p - macWorkspace call.cpu).toNat := by
      rw [mac_workspace, copy_offset_distance _ _ 32 (by omega)]; omega
    have b : 16 ≤ (p - macTailBuffer call.cpu).toNat := by
      rw [mac_tail_address, copy_offset_distance _ _ 96 (by omega)]; omega
    rw [shape.frame _ tag (by omega) a b]
    exact mac_initialized_frame call p away
  · refine ⟨⟨s, first, shape, firstTrace, pc, sp, ?_⟩⟩
    rw [finishStatus.observations_eq, epilogue.observations_eq]

end Crypto.Poly1305.RISCV64
