import Proofs.P256PointLoad.ARMEngine
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.P256.PointLoad.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation canRead_cells_eq caller_region_read caller_region_contains_offset)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted callerLeave addImm releaseLocals release_locals)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister writeWords_word writeWords_canRead decodedEvents decodedEvents_append
  restoreCode restore_code_events frameReturnEvents)

set_option maxRecDepth 15000
set_option maxHeartbeats 7000000

def KeepsShared {base : BitVec 64} (call : Invocation base) (s : State) : Prop :=
  ∀ region ∈ protectedInputs base call.cpu, ∀ p, region.Contains p → s.mem.cells p = call.cpu.mem.cells p

structure Returned (s t : State) : Prop where
  code : t.readReg64 .x0 = s.readReg64 .x0
  running : t.status = .Running
  memory : t.mem = s.mem

structure Restored (original t : State) : Prop where
  pc : t.pc = original.readReg64 .lr
  stack : t.sp = original.sp
  registers : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) = original.readReg64 (savedRegister i.val)

def exitEvents (pc stack link : BitVec 64) : List InstructionObservation :=
  ⟨pc, pc + 4#64, stack, stack + 128#64, []⟩ ::
    frameReturnEvents (pc + 4#64) (stack + 128#64) 96#64 link

private theorem leave_events (s : State) (aligned : ((s.sp + 128#64) &&& 15#64 == 0#64) = true)
    (readable : ∀ i : Fin 12, s.mem.canRead (s.sp + 128#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    decodedEvents leave s = exitEvents s.pc s.sp (s.mem.read64 (s.sp + 128#64 + 8#64)) := by
  have one : Arm64.execInstWithSvc Arm64.noSyscalls (addImm .sp .sp 128) s = releaseLocals s 128 :=
    release_locals s 128
  have observation : instructionObservation (addImm .sp .sp 128) s =
      ⟨s.pc, s.pc + 4#64, s.sp, s.sp + 128#64, []⟩ := by
    unfold instructionObservation
    rw [one]
    rfl
  change decodedEvents (addImm .sp .sp 128 :: restoreCode 96#64) s = _
  have frameAligned : (releaseLocals s 128).spAligned = true := aligned
  have frameReadable : ∀ i : Fin 12, (releaseLocals s 128).mem.canRead
      ((releaseLocals s 128).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := readable
  rw [decodedEvents, observation, one, restore_code_events _ _ frameAligned frameReadable]
  rfl

theorem restore_caller {base : BitVec 64} {c : Invocation base} {s : State} (engine : Engine c s)
    (site : s.pc = base + 468#64) :
    ∃ events, let t := runDecoded leave s
      LinkedExecution (imageAt base) s events t ∧ Returned s t ∧ Restored c.cpu t ∧ events.length = leave.length ∧
        events = exitEvents s.pc s.sp (c.cpu.readReg64 .lr) := by
  let t := runDecoded leave s
  let saves := savedRegion c.cpu
  have backing := invocation_tag_memory c
  have stack : s.sp + 128#64 = saves.base := by
    rw [engine.stack]
    change c.cpu.sp - 224#64 + 128#64 = c.cpu.sp - 96#64
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have aligned : ((s.sp + 128#64) &&& 15#64 == 0#64) = true := by
    rw [stack]
    change ((c.cpu.sp - 96#64) &&& 15#64 == 0#64) = true
    rw [backing.savesAligned]
    rfl
  have bound (i : Fin 12) : 8 * i.val + 8 ≤ saves.bytes := by
    change 8 * i.val + 8 ≤ 96
    have := i.isLt
    omega
  have readable (i : Fin 12) : s.mem.canRead (s.sp + 128#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [stack]
    let p := saves.base + BitVec.ofNat 64 (8 * i.val)
    have coverage (j : Nat) (h : j < 8) : saves.Contains (p + BitVec.ofNat 64 j) := by
      dsimp [p]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ backing.savesValid _ (by change 8 * i.val + j < 96; have := i.isLt; omega)
    have same (j : Nat) (h : j < 8) : s.mem.cells (p + BitVec.ofNat 64 j) = (frameMem c.cpu 96#64).cells (p + BitVec.ofNat 64 j) :=
      engine.saved _ (coverage j h)
    rw [canRead_cells_eq _ _ _ _ same]
    exact writeWords_canRead _ _ _ _ _ _ (caller_region_read _ _ backing.savesValid backing.savesReadable _ _ (bound i))
  have effect := leave_effect s aligned readable
  have live := effect.running.trans engine.active
  obtain ⟨events, fragment⟩ := fragment_replay return_checked site (engine.code .parent) live
  have linked := replay_linked (imageAt := imageAt base) (routine := Routine.parent) fragment
    (checkStraightLine_permitted return_checked)
  have savedValue (i : Fin 12) : s.mem.read64 (s.sp + 128#64 + BitVec.ofNat 64 (8 * i.val)) =
      c.cpu.readReg64 (savedRegister i.val) := by
    rw [stack, read_word_on backing.savesValid engine.saved _ (bound i)]
    exact writeWords_word _ _ _ 12 i.val i.isLt (by decide)
  refine ⟨events, linked, ⟨effect.output, live, effect.memory⟩, ⟨?_, ?_, fun i => (effect.saves i).trans (savedValue i)⟩, fragment.event_count, ?_⟩
  · rw [effect.pc, show s.sp + 136#64 = s.sp + 128#64 + 8#64 by rw [BitVec.add_assoc]; rfl]
    exact savedValue 1
  · rw [effect.stack, engine.stack]
    exact BitVec.sub_add_cancel _ _
  · have link : s.mem.read64 (s.sp + 128#64 + 8#64) = c.cpu.readReg64 .lr := savedValue 1
    rw [fragment.decoded_events, leave_events s aligned readable, link]

end Crypto.P256.PointLoad.ARM64
