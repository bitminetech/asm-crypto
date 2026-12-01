import Proofs.Poly1305.X86MacStart

namespace Crypto.Poly1305.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta address_delta DataAccess)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Event DataByte byteView byteView_write64 byteView_read64)
open Crypto.HMACSHA256 (copy_offset_distance)
open Crypto.HMACSHA256.X86_64 (pushedMemory PermittedAccesses)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

theorem LinkedReplay.callReady {base : Word} {routines : List CallRoutine} {initial s : Cpu} {a : Authority}
    {seen : List Event} (prior : LinkedReplay routines base a initial seen s) (label : CallLabel)
    (pc : s.rip = callPC base label) (live : s.ms = none)
    (code : ∀ r ∈ routines, loaded (routineInstructions r) (routineAddress base r) initial)
    (grants : ∀ r ∈ routines, CodeAuthority (routineInstructions r) (routineAddress base r) a)
    (caller : label.caller ∈ routines) (callee : label.callee ∈ routines)
    (linkWrite : ∀ j < 8, let p := s.regs.get .rsp - 8#64 + BitVec.ofNat 64 j; canonical p = true ∧ a.writable p) :
    CallReady base label a s := by
  let source := grants _ caller
  let target := grants _ callee
  have bound : (encoding label).offset + 5 < Crypto.Keccak256.byteLength (routineInstructions label.caller) := by
    cases label <;> decide +kernel
  have width : 0 < Crypto.Keccak256.byteLength (routineInstructions label.callee) := by cases label <;> decide +kernel
  have destination : canonical (routineAddress base label.callee) = true := by
    simpa only [BitVec.add_zero] using (target.code 0 width).1
  have next : canonical (resume base label) = true := by
    rw [resume, callPC, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (source.code _ bound).1
  have fetch : loaded (routineInstructions label.caller) (routineAddress base label.caller) s :=
    prior.keeps_code source (code _ caller)
  have access : PermittedAccesses a s (callInstruction label) [⟨true, s.regs.get .rsp - 8#64, 8⟩] := by
    constructor
    · intro p inside
      obtain ⟨i, hi, rfl⟩ := inside
      change i < 5 at hi
      rw [pc, callPC, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact source.code _ (by omega)
    · intro e member p inside
      obtain rfl := List.mem_singleton.mp member
      obtain ⟨i, hi, rfl⟩ := inside
      exact linkWrite i hi
  have enter := call_replay label s caller pc fetch live destination access
  have body := prior.keeps_code target (code _ callee)
  exact ⟨pc, live, fetch, enter.keeps_code target body, destination, next, access, source.separate⟩

theorem mac_link_address (s : Cpu) :
    macWorkspace s - 8#64 = (macStackRegion s).base + 72#64 := by
  rw [mac_workspace]
  change _ = (macStackRegion s).base + 72#64
  have split : (80#64 : Word) = 72#64 + 8#64 := rfl
  rw [split, ← BitVec.add_assoc, BitVec.add_sub_cancel]

theorem MacInvocation.linkWrite {base : Word} (call : MacInvocation base) {s : Cpu}
    (stack : s.regs.get .rsp = macWorkspace call.cpu) (i : Nat) (hi : i < 8) :
    let p := s.regs.get .rsp - 8#64 + BitVec.ofNat 64 i
    canonical p = true ∧ call.authority.writable p := by
  dsimp only
  rw [stack, mac_link_address, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact call.stack_write (72 + i) (by omega)

def macKeyWords {base : Word} (call : MacInvocation base) : KeyWords :=
  readKeyWords (byteView call.cpu.mem) (macKeyRegion call.cpu).base

def macInitialMemory {base : Word} (call : MacInvocation base) : Arm64.Memory :=
  initStateMemory (byteView ((pushedMemory call.cpu 6).writeSize .q
    (macWorkspace call.cpu - 8#64) (resume base .macInit))) (macWorkspace call.cpu) (macKeyWords call)

private theorem key_after_link {base : Word} (call : MacInvocation base) :
    readKeyWords (byteView ((pushedMemory call.cpu 6).writeSize .q
      (macWorkspace call.cpu - 8#64) (resume base .macInit))) (macKeyRegion call.cpu).base =
      macKeyWords call := by
  have word (i : Nat) (hi : i + 8 ≤ 32) :
      (byteView ((pushedMemory call.cpu 6).writeSize .q
        (macWorkspace call.cpu - 8#64) (resume base .macInit))).read64
          ((macKeyRegion call.cpu).base + BitVec.ofNat 64 i) =
      (byteView call.cpu.mem).read64 ((macKeyRegion call.cpu).base + BitVec.ofNat 64 i) := by
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    let p := (macKeyRegion call.cpu).base + BitVec.ofNat 64 (i + j.val)
    have outside : 216 ≤ (p - (macStackRegion call.cpu).base).toNat := by
      apply caller_outside_delta _ call.stackExtent
      intro hit
      exact call.stackKey _ ⟨hit, caller_region_contains_offset _ call.keyExtent _ (by
        change i + j.val < 32
        have := j.isLt
        omega)⟩
    change (byteView ((pushedMemory call.cpu 6).writeSize .q (macWorkspace call.cpu - 8#64) _)).cells p =
      (byteView call.cpu.mem).cells p
    rw [byteView_write64, Crypto.ARM64.Imported.write64_cells_outside]
    · simp only [byteView, Arm64.Memory.ofFn, mac_frame_outside call.cpu p outside]
    · rw [mac_link_address, copy_offset_distance _ _ 72 (by omega)]
      omega
  have atBase := word 0 (by decide)
  simp only [BitVec.add_zero] at atBase
  simp only [macKeyWords, readKeyWords, atBase, word 8 (by decide), word 16 (by decide), word 24 (by decide)]

structure MacInitialized (base : Word) (call : MacInvocation base) (out : Cpu) : Prop where
  pc : out.rip = resume base .macInit
  live : out.ms = none
  stack : out.regs.get .rsp = macWorkspace call.cpu
  target : out.regs.get .r12 = (macTagRegion call.cpu).base
  source : out.regs.get .rbp = (macPayloadRegion call.cpu call.message).base
  count : out.regs.get .r13 = BitVec.ofNat 64 call.message.bytes.size
  memory : byteView out.mem = macInitialMemory call

structure MacInitTrace {base : Word} (call : MacInvocation base) (events : List Event) : Prop where
  trace : ∃ s out observed, events = startObservations call.cpu ++ observed ∧
    MacHeaderState base call s ∧ ReturnedCall macRoutines base .macInit call.authority s out observed ∧
    Replay initInstructions (routineAddress base .initialize) call.authority
      (enteredCall base .macInit s) initProgram observed.tail out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8500000 in
theorem mac_initialize {base : Word} (call : MacInvocation base) :
    ∃ out events, LinkedReplay macRoutines base call.authority call.cpu events out ∧
      events.length = 35 ∧ MacInitialized base call out ∧ MacInitTrace call events := by
  obtain ⟨s, first, prior, length, state, firstTrace⟩ := mac_start call
  let label := CallLabel.macInit
  let entered := enteredCall base label s
  have caller : label.caller ∈ macRoutines := by simp [label, CallLabel.caller, macRoutines]
  have callee : label.callee ∈ macRoutines := by simp [label, CallLabel.callee, macRoutines]
  have site := prior.callReady label state.pc state.live call.code call.codeGrants caller callee (call.linkWrite state.stack)
  have arg0 : entered.regs.get .rdi = macWorkspace call.cpu :=
    (enteredCall_reg _ _ _ _ (by decide)).trans state.state
  have arg1 : entered.regs.get .rsi = (macKeyRegion call.cpu).base :=
    (enteredCall_reg _ _ _ _ (by decide)).trans state.key
  have argSP : entered.regs.get .rsp = (macStackRegion call.cpu).base + 72#64 := by
    rw [show entered.regs.get .rsp = s.regs.get .rsp - 8#64 by simp [entered, enteredCall], state.stack, mac_link_address]
  have entry : InitEntry entered := by
    refine ⟨state.live, enteredCall_return base label s ▸ site.canonicalResume, ?_, ?_⟩
    · intro i j a b hi hj clash
      simp only [arg1, arg0, BitVec.add_assoc, ← BitVec.ofNat_add, mac_workspace] at clash
      have left := caller_region_contains_offset _ call.keyExtent (8 * i + a.val) (by
        change 8 * i + a.val < 32
        have := a.isLt
        omega)
      have right := caller_region_contains_offset _ call.stackExtent (80 + 8 * j + b.val) (by
        change 80 + 8 * j + b.val < 216
        have := b.isLt
        omega)
      exact call.stackKey _ ⟨right, clash ▸ left⟩
    · intro i
      rw [argSP, arg0, mac_workspace, BitVec.add_assoc, Crypto.ARM64.Imported.bv_add_sub_add_left]
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      have := i.isLt
      omega
  have grants : InitGrants (routineAddress base .initialize) call.authority entered := by
    refine ⟨(call.codeGrants .initialize callee).code, ?_, ?_, ?_⟩
    · intro i hi
      change canonical (entered.regs.get .rsi + BitVec.ofNat 64 i) = true ∧
        call.authority.readable (entered.regs.get .rsi + BitVec.ofNat 64 i)
      rw [arg1]
      exact call.keyRead _ (caller_region_contains_offset _ call.keyExtent i hi)
    · intro i hi
      change canonical (entered.regs.get .rdi + BitVec.ofNat 64 i) = true ∧
        call.authority.writable (entered.regs.get .rdi + BitVec.ofNat 64 i)
      rw [arg0, mac_workspace, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact call.stack_write (80 + i) (by change i < 64 at hi; omega)
    · intro i hi
      rw [linkPtr, argSP, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact call.stack_read (72 + i) (by omega)
  obtain ⟨events, result, memory, body⟩ := init_call label s site rfl caller callee entry grants
  have a12 := result.saved ⟨2, by decide⟩
  have bp := result.saved ⟨1, by decide⟩
  have a13 := result.saved ⟨3, by decide⟩
  have called : entered.mem = (pushedMemory call.cpu 6).writeSize .q
      (macWorkspace call.cpu - 8#64) (resume base .macInit) := by
    change s.mem.writeSize .q (s.regs.get .rsp - 8#64) _ = _
    rw [state.memory, state.stack]
  have initMem : byteView (execute initProgram entered).mem = macInitialMemory call := by
    rw [memory, arg0, arg1, called, key_after_link call, macInitialMemory]
  refine ⟨_, first ++ events, prior.append result.replay, ?_,
    ⟨result.returns, result.running, result.stack.trans state.stack, a12.trans state.target,
      bp.trans state.source, a13.trans state.count, initMem⟩, ⟨s, _, events, by rw [firstTrace], state, result, body⟩⟩
  have size := body.event_count
  cases events with
  | nil =>
    have impossible : initProgram.length ≠ 0 := by decide
    exact (impossible size.symm).elim
  | cons e rest =>
    simp only [List.tail_cons] at size
    rw [List.length_append, List.length_cons, size, length]
    decide +kernel

end Crypto.Poly1305.X86_64
