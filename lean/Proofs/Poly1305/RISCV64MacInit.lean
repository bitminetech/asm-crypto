import Proofs.Poly1305.RISCV64MacStart

namespace Crypto.Poly1305.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.ARM64.Imported (caller_region_read caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Keccak256 (byteLength)

theorem LinkedReplay.callReady {base : Word} {routines : List CallRoutine} {s t : CPU} {events : List (List Crypto.RISCV64.Access)}
    (run : LinkedReplay routines base s events t) (label : CallLabel)
    (pc : t.pc = callPC base label)
    (code : ∀ r ∈ routines, loaded (routineInstructions r) (routineAddress base r) s)
    (grants : ∀ r ∈ routines, CodeGrants (routineInstructions r) (routineAddress base r) s)
    (caller : label.caller ∈ routines) (callee : label.callee ∈ routines) :
    CallReady base label t := by
  have one := run.keeps_code (grants _ caller) (code _ caller)
  have other := run.keeps_code (grants _ callee) (code _ callee)
  exact ⟨pc, one.2, one.1, other.2⟩

def macKeyWords {base : Word} (call : MacInvocation base) : KeyWords :=
  readKeyWords call.cpu.mem (macKeyRegion call.cpu).base

def macInitialMemory {base : Word} (call : MacInvocation base) : Arm64.Memory :=
  initStateMemory (macFrame call.cpu) (macWorkspace call.cpu) (macKeyWords call)

private theorem key_after_frame {base : Word} (call : MacInvocation base) :
    readKeyWords (macFrame call.cpu) (macKeyRegion call.cpu).base = macKeyWords call := by
  have word (i : Nat) (hi : i + 8 ≤ 32) :
      (macFrame call.cpu).read64 ((macKeyRegion call.cpu).base + BitVec.ofNat 64 i) =
      call.cpu.mem.read64 ((macKeyRegion call.cpu).base + BitVec.ofNat 64 i) := by
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply mac_frame_outside
    apply caller_outside_delta _ call.stackExtent
    intro inside
    exact call.stackKey _ ⟨inside, caller_region_contains_offset _ call.keyExtent _ (by
      change i + j.val < 32
      have := j.isLt
      omega)⟩
  have zero : (macFrame call.cpu).read64 (macKeyRegion call.cpu).base =
      call.cpu.mem.read64 (macKeyRegion call.cpu).base := by simpa using word 0 (by decide)
  rw [macKeyWords, readKeyWords]
  simp only [readKeyWords, zero, word 8 (by decide), word 16 (by decide), word 24 (by decide)]

structure MacInitialized (base : Word) (call : MacInvocation base) (out : CPU) : Prop where
  pc : out.pc = resume base .macInit
  stack : out.reg 2#5 = macWorkspace call.cpu
  target : out.reg 19#5 = (macTagRegion call.cpu).base
  source : out.reg 18#5 = (macPayloadRegion call.cpu call.message).base
  count : out.reg 20#5 = BitVec.ofNat 64 call.message.bytes.size
  memory : out.mem = macInitialMemory call

structure MacInitTrace {base : Word} (call : MacInvocation base) (events : List (List Crypto.RISCV64.Access)) : Prop where
  trace :
    ∃ s first out, MacHeaderState base call s ∧
      Replay initInstructions (routineAddress base .initialize) (enteredCall base .macInit s) initProgram first out ∧
      events = callerStartEvents call.cpu ++ (callInstruction .macInit).accesses s :: first

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem mac_initialize {base : Word} (call : MacInvocation base) :
    ∃ out events, LinkedReplay macRoutines base call.cpu events out ∧
      events.length = 132 ∧ MacInitialized base call out ∧ MacInitTrace call events := by
  obtain ⟨s, first, prior, length, shape, prefixTrace⟩ := mac_start call
  let label := CallLabel.macInit
  let entered := enteredCall base label s
  have caller : label.caller ∈ macRoutines := by simp [label, CallLabel.caller, macRoutines]
  have callee : label.callee ∈ macRoutines := by simp [label, CallLabel.callee, macRoutines]
  have ready := prior.callReady label shape.pc call.code call.codeGrants caller callee
  have region : CodeGrants initInstructions (routineAddress base .initialize) s :=
    (prior.keeps_code (call.codeGrants .initialize callee) (call.code .initialize callee)).1
  have arg0 : statePtr entered = macWorkspace call.cpu :=
    (enteredCall_reg base label s 11#5 (by decide)).trans shape.state
  have arg1 : keyPtr entered = (macKeyRegion call.cpu).base :=
    (enteredCall_reg base label s 10#5 (by decide)).trans shape.key
  have memory : entered.mem = s.mem := rfl
  have source : call.cpu.mem.canRead (macKeyRegion call.cpu).base 32 = true := by
    simpa only [BitVec.add_zero] using
      caller_region_read _ _ call.keyExtent call.keyRead 0 32 (by change 0 + 32 ≤ 32; decide)
  have entry : InitGrants (routineAddress base .initialize) entered := by
    refine ⟨region.align, region.executable, ?_, Nat.mod_one _, ?_, ?_⟩
    · change entered.mem.canRead (keyPtr entered) 32 = true
      rw [memory, arg1]
      exact prior.read_grant _ _ source
    · change (statePtr entered).toNat % 8 = 0
      rw [arg0]
      exact mac_workspace_aligned call
    · change entered.mem.canWrite (statePtr entered) 64 = true
      rw [memory, arg0, prior.write_grant, mac_workspace]
      exact call.stack_canWrite 32 64 (by decide)
  obtain ⟨events, replay, body⟩ := init_call label s ready rfl caller callee entry
  have kept (r : Reg) (hr : r = 18#5 ∨ r = 19#5 ∨ r = 20#5) :
      (execute initProgram entered).reg r = s.reg r := by
    refine (init_registers entered r ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).trans (enteredCall_reg base label s r ?_)
    all_goals rcases hr with rfl | rfl | rfl <;> decide
  have mem := (init_execution entered).2
  change (execute initProgram entered).mem = initStateMemory entered.mem (statePtr entered)
    (readKeyWords entered.mem (keyPtr entered)) at mem
  rw [memory, shape.memory, arg0, arg1, key_after_frame call] at mem
  refine ⟨_, first ++ events, prior.append replay.replay, ?_,
    ⟨replay.returns, replay.stack.trans shape.stack, (kept 19#5 (Or.inr (Or.inl rfl))).trans shape.target,
     (kept 18#5 (Or.inl rfl)).trans shape.source, (kept 20#5 (Or.inr (Or.inr rfl))).trans shape.count, mem⟩,
    ⟨⟨s, events.tail, _, shape, body, congrArg₂ List.append prefixTrace replay.observation⟩⟩⟩
  have count := body.event_count
  have nonempty : events ≠ [] := by
    intro empty
    rw [empty] at count
    exact (by decide +kernel : ([] : List (List Crypto.RISCV64.Access)).tail.length ≠ initProgram.length) count
  cases events with
  | nil => exact (nonempty rfl).elim
  | cons e rest =>
    simp only [List.tail_cons] at count
    rw [List.length_append, length, List.length_cons, count]
    decide +kernel

end Crypto.Poly1305.RISCV64
