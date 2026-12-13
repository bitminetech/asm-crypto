import Proofs.Poly1305.X86MacTailCall
import Proofs.Poly1305.Composition

namespace Crypto.Poly1305.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (address_delta caller_outside_delta caller_region_contains_offset)
open Crypto.X86_64 (Event DataByte byteView byteView_read64 byteView_write64 savedReg)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (copy_offset_distance)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset frame_saved_word frame_saved_memory returnCode returnSlots
  restoredState restored_stack_and_link restored_status restored_register restored_live)
open Crypto.ChaCha20 (readBytes)
open EthLib.Cryptography.ChaCha20Poly1305 (poly1305)

private theorem emit_key_word {base : Word} (call : MacInvocation base) {s : Cpu}
    (facts : MacAbsorbed base call s) (i : Nat) (lo : 3 ≤ i) (hi : i < 8) :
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
  · exact state_off_tail _ _ (by omega)

structure MacTagReady (base : Word) (call : MacInvocation base) (out : Cpu) : Prop where
  pc : out.rip = routineAddress base .authenticate + 0xbc#64
  live : out.ms = none
  stack : out.regs.get .rsp = macWorkspace call.cpu
  tag : readBytes (byteView out.mem) (macTagRegion call.cpu).base 16 = poly1305 call.key call.message.bytes
  frame : ∀ p, 16 ≤ (p - (macTagRegion call.cpu).base).toNat →
    80 ≤ (p - (macStackRegion call.cpu).base).toNat → 24 ≤ (p - macWorkspace call.cpu).toNat →
    32 ≤ (p - macTailBuffer call.cpu).toNat → (byteView out.mem).cells p = (macInitialMemory call).cells p

structure MacEmitTrace {base : Word} (call : MacInvocation base) (events : List Event) : Prop where
  trace : ∃ s first last, let w := execute macEmitArgs s; let t := enteredCall base .macEmit w
    events = first ++ observations macEmitArgs s ++ last ∧ MacAbsorbedTrace call first ∧
    s.rip = routineAddress base .authenticate + 0xb1#64 ∧ s.ms = none ∧
    w.rip = callPC base .macEmit ∧ w.regs.get .rsp = macWorkspace call.cpu ∧
    t.regs.get .rdi = macWorkspace call.cpu ∧ t.regs.get .rsi = (macTagRegion call.cpu).base ∧
    last = callTrace .macEmit w ++ last.tail ∧
    Replay emitInstructions (routineAddress base .emit) call.authority t emitProgram last.tail (execute emitProgram t)

attribute [local irreducible] execute

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10300000 in
theorem mac_emit_tag {base : Word} (call : MacInvocation base) :
    ∃ out events, LinkedReplay macRoutines base call.authority call.cpu events out ∧
      events.length ≤ 2775 + 160 * macFullLength call.message.bytes.size ∧ MacTagReady base call out ∧ MacEmitTrace call events := by
  obtain ⟨s, first, prior, bound, ready, observed⟩ := mac_absorb_all call
  let label := CallLabel.macEmit
  let work := execute macEmitArgs s
  let called := enteredCall base label work
  obtain ⟨mem, pc, live, sp, state, tag⟩ := mac_emit_args_effect s ready.live
  have member : label.caller ∈ macRoutines := by simp [label, CallLabel.caller, macRoutines]
  have callee : label.callee ∈ macRoutines := by simp [label, CallLabel.callee, macRoutines]
  have grant : DataGrants call.authority macEmitArgs s := by
    repeat' first | exact True.intro | refine ⟨⟨[], rfl, by simp⟩, ?_⟩
  obtain ⟨setup, prep, proof⟩ := prior.fragment (r := .authenticate) member mac_fragments_checked.2.2.2.2.2.2.1 ready.pc
    (call.code _ member) (call.codeGrants _ member) grant live
  have atCall : work.rip = callPC base label := by
    rw [pc, ready.pc, BitVec.add_assoc]
    rfl
  have spHere := sp.trans ready.stack
  have site := prep.callReady label atCall live call.code call.codeGrants member callee (call.linkWrite spHere)
  have p0 : work.regs.get .rdi = macWorkspace call.cpu := state.trans ready.stack
  have p1 : work.regs.get .rsi = (macTagRegion call.cpu).base := tag.trans ready.target
  have a : called.regs.get .rdi = macWorkspace call.cpu := (enteredCall_reg _ _ _ _ (by decide)).trans p0
  have b : called.regs.get .rsi = (macTagRegion call.cpu).base := (enteredCall_reg _ _ _ _ (by decide)).trans p1
  have link : called.regs.get .rsp = (macStackRegion call.cpu).base + 72#64 := by
    rw [show called.regs.get .rsp = work.regs.get .rsp - 8#64 by simp [enteredCall, called], spHere, mac_link_address]
  have code := call.codeGrants _ callee
  have entry : LeafGrants emitImage (routineAddress base .emit) call.authority called := by
    refine ⟨code.code, ?_, ?_, ?_⟩
    · intro i hi
      change Readable call.authority (called.regs.get .rdi + BitVec.ofNat 64 i)
      change i < 64 at hi
      rw [a, mac_workspace, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact call.stack_read (80 + i) (by omega)
    · intro i hi
      change Writable call.authority (called.regs.get .rsi + BitVec.ofNat 64 i)
      exact b.symm ▸ call.tagWrite _ (caller_region_contains_offset _ call.tagExtent i hi)
    · intro i hi
      rw [linkPtr, link, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact call.stack_read (72 + i) (by omega)
  have apart (i : Fin 8) : 16 ≤ (called.regs.get .rsp + BitVec.ofNat 64 i.val - called.regs.get .rsi).toNat := by
    rw [link, b, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply caller_outside_delta _ call.tagExtent
    intro hit
    exact call.stackTag _ ⟨caller_region_contains_offset _ call.stackExtent (72 + i.val)
      (by change 72 + i.val < 232; have := i.isLt; omega), hit⟩
  have keep (p : Word) (away : 80 ≤ (p - (macStackRegion call.cpu).base).toNat) :
      (byteView called.mem).cells p = (byteView s.mem).cells p := by
    rw [write_link_preserves call label work spHere p (by rw [copy_offset_distance _ _ 72 (by omega)]; omega), mem]
  have prev (i : Nat) (hi : i < 8) :
      (byteView called.mem).read64 (macWorkspace call.cpu + BitVec.ofNat 64 (8 * i)) =
      (byteView s.mem).read64 (macWorkspace call.cpu + BitVec.ofNat 64 (8 * i)) := by
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply keep
    rw [mac_workspace, BitVec.add_assoc, address_delta]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    have := j.isLt
    omega
  have value : stateAccumulator (byteView called.mem) (macWorkspace call.cpu) =
      macAccumulator (macLow call) (macHigh call) call.message.bytes := by
    have first := prev 0 (by decide)
    change (byteView called.mem).read64 (macWorkspace call.cpu + 0#64) =
      (byteView s.mem).read64 (macWorkspace call.cpu + 0#64) at first
    simp only [BitVec.add_zero] at first
    rw [stateAccumulator, first, show (byteView called.mem).read64 (macWorkspace call.cpu + 8#64) = _ from prev 1 (by decide),
      show (byteView called.mem).read64 (macWorkspace call.cpu + 16#64) = _ from prev 2 (by decide)]
    exact ready.accumulator
  have reduced : stateAccumulator (byteView called.mem) (work.regs.get .rdi) < 2 * modulus := by
    rw [p0, value]
    exact (ready.accumulator ▸ ready.reduced).trans_le (by decide)
  obtain ⟨events, run, wrote, frame, body⟩ := emit_call label work site rfl member callee entry apart reduced
  let out := execute emitProgram called
  have addend : stateAddend (byteView called.mem) (macWorkspace call.cpu) = keyAddend call.key := by
    rw [stateAddend, show (byteView called.mem).read64 (macWorkspace call.cpu + 48#64) = _ from prev 6 (by decide),
      show (byteView called.mem).read64 (macWorkspace call.cpu + 56#64) = _ from prev 7 (by decide),
      show (byteView s.mem).read64 (macWorkspace call.cpu + 48#64) = _ from emit_key_word call ready 6 (by decide) (by decide),
      show (byteView s.mem).read64 (macWorkspace call.cpu + 56#64) = _ from emit_key_word call ready 7 (by decide) (by decide)]
    have encoded := readKeyWords_addend (byteView call.cpu.mem) (macKeyRegion call.cpu).base
    rw [call.keyEncoding] at encoded
    exact encoded
  have rKey : macLow call + radix * macHigh call = EthLib.Cryptography.ChaCha20Poly1305.clampR call.key := by
    have clamped := readKeyWords_clamp (byteView call.cpu.mem) (macKeyRegion call.cpu).base
    rw [call.keyEncoding] at clamped
    exact clamped
  rw [p0, p1, value, addend] at wrote
  have output := wrote.trans (mac_tag call.key call.message.bytes _ _ _ rKey (clampHigh_divisible _) rfl)
  refine ⟨out, first ++ setup ++ events, prep.append run.replay, ?_, ⟨?_, run.running, run.stack.trans spHere, output, ?_⟩,
    ⟨s, first, events, by rw [proof.observations_eq], observed, ready.pc, ready.live, atCall, spHere, a, b, run.observation, body⟩⟩
  · have size := body.event_count
    rw [List.length_append, List.length_append, proof.event_count]
    have n : emitProgram.length ≤ 22 := by decide +kernel
    have m : macEmitArgs.length = 2 := by decide
    rw [m]
    cases events <;> simp only [List.tail_nil, List.tail_cons, List.length_nil, List.length_cons] at size ⊢ <;> omega
  · rw [show out.rip = resume base label from run.returns, resume, callPC, BitVec.add_assoc]
    rfl
  · intro p h st stateAway tailAway
    have bytes := frame p (by rwa [p1])
    have cells : (byteView out.mem).cells p = (byteView called.mem).cells p := congrArg (fun x => some (none, x)) bytes
    rw [cells, keep p st]
    exact ready.frame p st stateAway tailAway

theorem mac_return_observations (s : Cpu) (live : s.ms = none) :
    dataEvents (returnCode 104#64 4) s = some
      (([0, 8, 16, 24, 32, 40, 48] : List Nat).map
        fun i => readWord (s.regs.get .rsp + 104#64 + BitVec.ofNat 64 i)) := by
  rw [return_observations _ _ _ live]
  simp [popData, returnSlots, BitVec.add_assoc]

structure MacSerial {base : Word} (call : MacInvocation base) (out : Cpu) : Prop where
  status : out.regs.get .rax = 0#64
  returns : out.rip = call.cpu.mem.readSize .q (call.cpu.regs.get .rsp)
  stack : out.regs.get .rsp = call.cpu.regs.get .rsp + 8#64
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = call.cpu.regs.get (savedReg i)
  tag : readBytes (byteView out.mem) (macTagRegion call.cpu).base 16 = poly1305 call.key call.message.bytes
  frame : ∀ p, 232 ≤ (p - (macStackRegion call.cpu).base).toNat →
    16 ≤ (p - (macTagRegion call.cpu).base).toNat → (byteView out.mem).cells p = (byteView call.cpu.mem).cells p

structure MacTrace {base : Word} (call : MacInvocation base) (events : List Event) : Prop where
  trace : ∃ s ready first,
    events = first ++ observations macSuccess s ++ observations (returnCode 104#64 4) ready ∧
    MacEmitTrace call first ∧ s.rip = routineAddress base .authenticate + 0xbc#64 ∧ s.ms = none ∧
    ready.rip = routineAddress base .authenticate + 0xc1#64 ∧ ready.regs.get .rsp = macWorkspace call.cpu ∧
    ready.ms = none ∧ (execute (returnCode 104#64 4) ready).ms = none

set_option maxRecDepth 8192 in
set_option maxHeartbeats 11000000 in
theorem mac_serial {base : Word} (call : MacInvocation base) :
    ∃ out events, LinkedReplay macRoutines base call.authority call.cpu events out ∧
      events.length ≤ 2784 + 160 * macFullLength call.message.bytes.size ∧ MacSerial call out ∧ MacTrace call events := by
  obtain ⟨s, first, prior, bound, shape, observed⟩ := mac_emit_tag call
  let ready := execute macSuccess s
  have step : ready = {s with regs := s.regs.set .rax 0#64, rip := s.rip + 5#64} := by
    rw [show ready = execute macSuccess s from rfl, macSuccess, execute]
    exact immediate_effect _ _ _ (by decide) shape.live
  have member : CallRoutine.authenticate ∈ macRoutines := by simp [macRoutines]
  have code := call.code _ member
  have rights := call.codeGrants _ member
  have running : ready.ms = none := by rw [step]; exact shape.live
  have noMem : DataGrants call.authority macSuccess s := ⟨⟨[], rfl, by simp⟩, trivial⟩
  obtain ⟨setup, front, finishStatus⟩ := prior.fragment member mac_fragments_checked.2.2.2.2.2.2.2 shape.pc code rights noMem running
  have pc : ready.rip = routineAddress base .authenticate + 0xc1#64 := by
    rw [step]
    change s.rip + 5#64 = _
    rw [shape.pc, BitVec.add_assoc]
    rfl
  have memory : ready.mem = s.mem := by rw [step]
  have sp : ready.regs.get .rsp = macWorkspace call.cpu := by
    rw [step]
    exact (Regs.get_set_ne _ _ _ _ (by decide)).trans shape.stack
  have wins : ready.regs.get .rax = 0#64 := by rw [step]; exact Regs.get_set_same s.regs .rax 0#64
  have savedSP : ready.regs.get .rsp + 104#64 = savedBase call.cpu := by
    rw [sp, macWorkspace, callerStack, BitVec.sub_add_cancel]
    rfl
  have linkSP : ready.regs.get .rsp + 104#64 + 48#64 = call.cpu.regs.get .rsp := by
    rw [savedSP, savedBase, BitVec.sub_add_cancel]
  have kept (p : Word) (a : 232 ≤ (p - (macStackRegion call.cpu).base).toNat)
      (b : 16 ≤ (p - (macTagRegion call.cpu).base).toNat) :
      (byteView s.mem).cells p = (byteView call.cpu.mem).cells p := by
    have d : 24 ≤ (p - macWorkspace call.cpu).toNat := by rw [mac_workspace, copy_offset_distance _ _ 80 (by omega)]; omega
    have e : 32 ≤ (p - macTailBuffer call.cpu).toNat := by rw [mac_tail_address, copy_offset_distance _ _ 144 (by omega)]; omega
    rw [shape.frame _ b (by omega) d e]
    exact mac_initial_frame call p a
  have link : ready.mem.readSize .q (ready.regs.get .rsp + 104#64 + 48#64) =
      call.cpu.mem.readSize .q (call.cpu.regs.get .rsp) := by
    rw [linkSP, memory, byteView_read64, byteView_read64]
    apply read64_eq_of_cells
    intro j
    let addr := call.cpu.regs.get .rsp + BitVec.ofNat 64 j.val
    have member : (macLinkRegion call.cpu).Contains addr := caller_region_contains_offset _ call.linkExtent j.val j.isLt
    exact kept addr (caller_outside_delta _ call.stackExtent addr (fun hs => call.stackLink _ ⟨hs, member⟩))
      (caller_outside_delta _ call.tagExtent addr (fun ht => call.tagLink _ ⟨ht, member⟩))
  have allowed : DataGrants call.authority (returnCode 104#64 4) ready := by
    apply data_grants_of_events (mac_return_observations ready running)
    rw [savedSP]
    intro e belongs p hit
    obtain ⟨off, membership, rfl⟩ := List.mem_map.mp belongs
    obtain ⟨j, hj, rfl⟩ := hit
    change j < 8 at hj
    have read : off ≤ 40 ∨ off = 48 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at membership
      omega
    rcases read with here | rfl
    · change Readable call.authority (savedBase call.cpu + BitVec.ofNat 64 off + BitVec.ofNat 64 j)
      rw [mac_saved_base, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact call.stack_read (184 + (off + j)) (by omega)
    · change Readable call.authority (savedBase call.cpu + 48#64 + BitVec.ofNat 64 j)
      rw [savedBase, BitVec.sub_add_cancel]
      exact call.linkRead _ (caller_region_contains_offset _ call.linkExtent j hj)
  let out := execute (returnCode 104#64 4) ready
  have execution : out = restoredState ready 104#64 4 :=
    caller_leave_execution _ _ _ running (by rw [link]; exact call.returnCanonical)
  have awake : out.ms = none := by rw [execution, restored_live]; exact running
  obtain ⟨events, run, tail⟩ := front.fragment member caller_frames_checked.2.1 pc code rights allowed awake
  obtain ⟨stack, finalPC, finalMem⟩ := restored_stack_and_link ready 104#64 4
  have finalMemory : out.mem = s.mem := by rw [execution, finalMem, memory]
  have beforeSaved (i : Fin 6) : ready.mem.readSize .q (savedBase call.cpu + BitVec.ofNat 64 (savedOffset i)) =
      call.cpu.regs.get (savedReg i) := by
    have original := frame_saved_word .entry call.cpu i
    rw [frame_saved_memory, byteView_read64] at original
    rw [memory, byteView_read64]
    refine (read64_eq_of_cells _ (fun j => ?_)).trans original
    have iFit := i.isLt
    have jFit := j.isLt
    let k := 184 + (savedOffset i + j.val)
    have low : 184 ≤ k := by dsimp [k]; omega
    have high : k < 232 := by dsimp [k, savedOffset]; omega
    let p := (macStackRegion call.cpu).base + BitVec.ofNat 64 k
    have same : savedBase call.cpu + BitVec.ofNat 64 (savedOffset i) + BitVec.ofNat 64 j.val = p := by
      rw [mac_saved_base, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [same]
    have d : (p - (macStackRegion call.cpu).base).toNat = k := by
      change ((macStackRegion call.cpu).base + BitVec.ofNat 64 k - (macStackRegion call.cpu).base).toNat = k
      rw [address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have stateAway : 64 ≤ (p - macWorkspace call.cpu).toNat := by
      rw [mac_workspace, copy_offset_distance _ _ 80 (by omega)]
      omega
    have tailAway : 32 ≤ (p - macTailBuffer call.cpu).toNat := by
      rw [mac_tail_address, copy_offset_distance _ _ 144 (by omega)]
      omega
    have tagAway := caller_outside_delta _ call.tagExtent p (fun hit =>
      call.stackTag _ ⟨caller_region_contains_offset _ call.stackExtent k high, hit⟩)
    rw [shape.frame p tagAway (by omega) (by omega) tailAway, macInitialMemory, initStateMemory_frame _ _ _ _ stateAway,
      byteView_write64, Crypto.ARM64.Imported.write64_cells_outside]
    rw [mac_link_address, copy_offset_distance _ _ 72 (by omega)]
    omega
  refine ⟨out, first ++ setup ++ events, run, ?_, ⟨?_, ?_, ?_, awake, ?_, ?_, ?_⟩,
    ⟨s, ready, first, by rw [finishStatus.observations_eq, tail.observations_eq], observed, shape.pc, shape.live,
      pc, sp, running, awake⟩⟩
  · rw [List.length_append, List.length_append, finishStatus.event_count, tail.event_count]
    change first.length + 1 + 8 ≤ _
    omega
  · rw [execution, restored_status]
    exact wins
  · rw [execution, finalPC]
    exact link
  · rw [execution, stack]
    calc
      ready.regs.get .rsp + 104#64 + 56#64 = ready.regs.get .rsp + 104#64 + 48#64 + 8#64 := by
        rw [BitVec.add_assoc (ready.regs.get .rsp + 104#64)]
        rfl
      _ = _ := congrArg (· + 8#64) linkSP
  · intro i
    rw [execution, restored_register, savedSP]
    exact beforeSaved i
  · rw [finalMemory]
    exact shape.tag
  · intro p a b
    rw [finalMemory]
    exact kept p a b

end Crypto.Poly1305.X86_64
