import Proofs.KzgRootsOfUnity.Qualified.ARMStart
import Proofs.HMACSHA256.ARM64FrameTrace

set_option autoImplicit false
set_option maxRecDepth 24000

namespace Crypto.Kzg.RootsOfUnity.Qualified.ARM64

open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (InstructionObservation runDecoded addWithCarry64_add
  caller_region_read caller_region_contains_offset)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.HMACSHA256.ARM64 (decodedEvents restoreCode frameMem savedRegister writeWords_word read64_eq_of_cells)
open Crypto.Kzg.FrPow.ARM64 (Restoration restore_effect)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted run_append)
open Crypto.X25519.Mul.ARM64 (movz)

def returnedFromLocals (s : State) : State :=
  ((s.writeReg64 .x0 0).writeReg64 .sp (s.sp + 80#64)).setPC (s.pc + 8#64)

theorem finish_head (s : State) :
    runDecoded [movz .x0 0, .addSubImm .W64 .ADD .sp .sp 80 false] s = returnedFromLocals s := by
  simp [runDecoded, movz, returnedFromLocals, Arm64.execInstWithSvc, Arm64.execMoveWide,
    Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add, State.readReg, State.writeReg,
    State.advancePC, State.setPC, State.readReg64, State.writeReg64, BitVec.add_assoc]

theorem restoration {base : Word} {s t : State} {order : Nat}
    (a : Invocation base s order) {events : List InstructionObservation}
    (path : LinkedExecution (imageAt base) s events t) (stack : t.sp = locals s)
    (saves : ∀ p, (saveArea s).Contains p → t.mem.cells p = (frameMem s 96).cells p) :
    Restoration s (returnedFromLocals t) := by
  have address : (returnedFromLocals t).sp = s.sp - 96#64 := by
    change t.sp + 80#64 = _
    rw [stack, locals, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  have saveBase : (saveArea s).base = s.sp - 96#64 := by
    change (Crypto.HMACSHA256.regionSlice (frameArea s) 272 96).base = _
    rw [save_slot]; rfl
  have valid := saveArea_valid a
  refine ⟨address, by simp [State.spAligned, address, a.saveGrants.saveAligned], ?_, ?_⟩
  · intro i
    change t.mem.canRead ((returnedFromLocals t).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true
    rw [address, ← saveBase]
    exact readable_after path _ _ (caller_region_read _ _ valid
      (fun p h => a.stackRead p (saveArea_inside a h)) _ _
      (by change 8 * i.val + 8 ≤ 96; omega))
  · intro i
    change t.mem.read64 ((returnedFromLocals t).sp + BitVec.ofNat 64 (8 * i.val)) = _
    rw [address, ← saveBase]
    have same : t.mem.read64 ((saveArea s).base + BitVec.ofNat 64 (8 * i.val)) =
        (frameMem s 96).read64 ((saveArea s).base + BitVec.ofNat 64 (8 * i.val)) := by
      apply read64_eq_of_cells
      intro j
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact saves _ (caller_region_contains_offset _ valid _
        (by change 8 * i.val + j.val < 96; omega))
    rw [same, saveBase]
    exact writeWords_word _ _ _ 12 i.val i.isLt (by decide)

structure FinishFacts (base : Word) (entry s out : State) : Prop where
  path : ∃ events, events.length = 9 ∧ LinkedExecution (imageAt base) s events out
  canonical : LinkedExecution (imageAt base) s (decodedEvents finishCode s) out
  pc : out.pc = entry.readReg64 .lr
  stack : out.sp = entry.sp
  memory : out.mem = s.mem
  live : out.status = .Running
  status : out.readReg64 .x0 = 0
  regs : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = entry.readReg64 (savedRegister i.val)

theorem finish_path {base : Word} {entry s : State} (ready : Restoration entry (returnedFromLocals s))
    (pc : s.pc = base + 0xd8#64) (live : s.status = .Running)
    (loaded : (imageAt base .roots).CodeLoaded s.mem) :
    FinishFacts base entry s (runDecoded finishCode s) := by
  have effect : runDecoded finishCode s = runDecoded (restoreCode 96#64) (returnedFromLocals s) := by
    change runDecoded ([movz .x0 0, .addSubImm .W64 .ADD .sp .sp 80 false] ++ restoreCode 96#64) s = _
    rw [run_append, finish_head]
  obtain ⟨ret, sp, mem, status, success, regs⟩ := restore_effect ready
  have awake : (runDecoded finishCode s).status = .Running := by rw [effect, status]; exact live
  have checked := fragment_starts.2.2.2.2.2.2.2.2.2.2
  obtain ⟨events, replay⟩ := fragment_replay checked pc loaded awake
  rw [Crypto.Poly1305.ARM64.Replay.decoded_events replay] at replay
  have trace := replay_linked (imageAt := imageAt base) (routine := Code.roots) replay
    (checkStraightLine_permitted checked)
  refine ⟨⟨_, replay.event_count.trans (by rfl), trace⟩, trace, ?_, ?_, ?_, awake, ?_, ?_⟩
  · exact (congrArg State.pc effect).trans ret
  · exact (congrArg State.sp effect).trans sp
  · exact (congrArg State.mem effect).trans mem
  · exact (congrArg (fun state => State.readReg64 state .x0) effect).trans (success.trans (by rfl))
  · intro i
    exact (congrArg (fun state => State.readReg64 state (savedRegister i.val)) effect).trans (regs i)

def stepBound (order : Nat) : Nat :=
  300 + Crypto.Kzg.FrPow.ARM64.stepBound + 227 * (order - 1)

theorem serial {base : Word} {s : State} {order : Nat} (a : ScopedInvocation base s order) :
    ∃ out events, LinkedExecution (imageAt base) s events out ∧ events.length ≤ stepBound order ∧
      out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧ out.status = .Running ∧ out.readReg64 .x0 = 0 ∧
      (∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)) ∧
      Prefix out.mem (s.readReg64 .x1) order order ∧
      (∀ p, ¬(frameArea s).Contains p → ¬(tableArea s order).Contains p → out.mem.cells p = s.mem.cells p) := by
  obtain ⟨first, before, _⟩ := before_table a
  obtain ⟨start, ⟨_, setupSize, setup⟩, initialized, dest, stack, saves, _, _⟩ := start_loop a before
  obtain ⟨last, result⟩ := run_loop initialized
  obtain ⟨_, loopSize, iterations⟩ := result.path
  have reached := setup.append iterations
  have ready := restoration a.toInvocation reached (result.stack.trans stack) (by
    intro p member
    exact (result.frame p (by
      rw [dest]; exact fun h => a.localSeparate p ⟨saveArea_inside a.toInvocation member, h⟩)).trans (saves p member))
  have finish := finish_path ready result.pc result.live (reached.keeps_code (a.loaded .roots))
  obtain ⟨_, finishSize, returnPath⟩ := finish.path
  have complete := reached.append returnPath
  refine ⟨_, _, complete, ?_, finish.pc, finish.stack, finish.live, finish.status, finish.regs, ?_, ?_⟩
  · simp only [stepBound, List.length_append, loopSize, finishSize]; omega
  · rw [finish.memory, ← dest]
    exact result.written
  · intro p notStack notTable
    apply fixed_after complete
    cases writable : writableByte s.mem p
    · rfl
    · rcases a.permissions.write p writable with stack | table
      · exact False.elim (notStack stack)
      · exact False.elim (notTable table)

end Crypto.Kzg.RootsOfUnity.Qualified.ARM64
