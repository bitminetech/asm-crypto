import Proofs.BlsFp2Inverse.RISCVFullInverse
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsFp2Inverse.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.BlsFpPow.RISCV64.Standard (ReadSame)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_regs view_pc restrictMem restricted_read8 restore_replay)
open Crypto.BlsFpInverse.RISCV64.Standard (EnclosingFull EnclosingSail restore_enclosing widen_placement)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay CheckedSailImage)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.ARM64.Imported (canExec_cells_eq read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256 (BorrowedNative)

structure Resources.Environment {base : Addr} (c : Resources base) where
  schedule : MemorySchedule (scope base c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (scope base c.cpu) (event tick state)
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu
  ram : ∀ p, (scope base c.cpu).protected p → RAMWindow p 1

def SailExecution {base : Addr} {c : Resources base} (env : c.Environment)
    (events : List (List Access)) (out : CPU) : Prop :=
  ∃ final, SailPath env.schedule base 0 env.machine c.cpu events final out ∧
    StateAgrees final out ∧ SystemRegistersAgree env.machine final

structure Result {base : Addr} (c : Resources base) (out : CPU) : Prop where
  value : outputValue c.cpu out = reference (inputValue c.cpu)
  status : out.reg 10#5 = 0#64
  returns : out.pc = c.cpu.reg 1#5
  stack : out.reg 2#5 = c.cpu.reg 2#5
  link : out.reg 1#5 = c.cpu.reg 1#5
  kept : Kept c.cpu out
  frame : ∀ p, (scope base c.cpu).protected p → ¬(frame c.cpu).Contains p →
    ¬(outputArea (layout c.cpu)).Contains p → out.mem.cells p = c.cpu.mem.cells p

theorem output_agreement {base : Addr} (c : Invocation base) {s t : CPU}
    (same : BorrowAgreement (scope base c.cpu).protected s t) :
    outputValue c.cpu s = outputValue c.cpu t := by
  have retained (offset : Nat) (slot : (Slot.output offset).tracked) :
      readLimbs s.mem ((layout c.cpu).output + BitVec.ofNat 64 offset) =
      readLimbs t.mem ((layout c.cpu).output + BitVec.ofNat 64 offset) := by
    have stays : ReadSame s.mem t.mem ((Slot.output offset).area (layout c.cpu)) :=
      fun p h => same.memory p (.inr (.inl (slot_inside (valid_layout c) _ slot p h)))
    exact stays.limbs (slot_valid (valid_layout c) _ slot) (by change 48 ≤ 48; decide)
  have lo := retained 0 (by decide)
  have hi := retained 48 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at lo
  unfold outputValue coefficients Crypto.BlsFp2Add.Coefficients.values
  rw [lo, hi]

inductive FullPath (base : Addr) : CPU → List (List Access) → CPU → Prop where
  | empty (s : CPU) : FullPath base s [] s
  | segment {i : Image} {s t : CPU} {trace : List (List Access)}
      (path : Replay (codeBytes i) (codeBase base i) s trace t) : FullPath base s trace t
  | inverse {s t : CPU} {trace : List (List Access)}
      (path : EnclosingFull (base := inverseAt base) s trace t) : FullPath base s trace t
  | append {s m t : CPU} {a b : List (List Access)} (first : FullPath base s a m)
      (last : FullPath base m b t) : FullPath base s (a ++ b) t

private theorem realize_segment_full {base : Addr} {c : Resources base} {i : Image}
    {s t full current : CPU} {events : List (List Access)}
    (path : Replay (codeBytes i) (codeBase base i) s events t)
    (certified : CheckedSailImage (codeBytes i)) (context : Context (clipped c) s)
    (small : s = view (scope base c.cpu) full)
    (env : c.Environment) (tick : Nat)
    (agree : BorrowAgreement (scope base c.cpu).protected full current)
    {machine : Machine} (board : ScalarBoard machine) (state : StateAgrees machine current) :
    ∃ raw final out, Replay (codeBytes i) (codeBase base i) full events raw ∧ t = view (scope base c.cpu) raw ∧
      (∀ p, ¬(scope base c.cpu).exclusive p → raw.mem.cells p = full.mem.cells p) ∧
      SailPath env.schedule base tick machine current events final out ∧ StateAgrees final out ∧
      SystemRegistersAgree machine final ∧ BorrowAgreement (scope base c.cpu).protected raw out := by
  have rights := path.borrowed_accesses ((clipped c).permissions.preserved context.permissions)
  obtain ⟨raw, replay, seen, frame⟩ := restore_replay path full small
  have held := resources_code_held c i
  obtain ⟨out, scheduled, result⟩ := replay.scheduled env.schedule tick agree
    (fun e he a ha => within_scope (rights e he a ha)) (fun j h => held j (by omega))
  have placed : ChunkCodePlacement (codeBytes i) (codeBase base i) full.mem := by
    apply widen_placement (sc := scope base c.cpu)
    refine ⟨(c.placement i).window, ?_, certified.packed⟩
    change (view (scope base c.cpu) full).mem.canExec (codeBase base i) _ = true
    rw [← small]
    exact context.mapped.executable i
  have scheduleCode : ScheduledCode env.schedule (codeBytes i) (codeBase base i) current := by
    refine ⟨?_, ⟨placed.window, ?_, placed.packed⟩, fun off fits => held off (by omega), ?_⟩
    · intro j fits
      have same := agree.memory _ (held j (by omega))
      have code := context.mapped.encoded i j fits
      change UInt8.ofBitVec (s.mem.read8 (codeBase base i + BitVec.ofNat 64 j)) = _ at code
      rw [small, view_mem, restricted_read8] at code
      exact (congrArg UInt8.ofBitVec (read8_of_cell _ same.symm)).trans code
    · have same (j : Nat) (fits : j < byteLength (codeBytes i) + 2) := agree.memory _ (held j fits)
      exact (canExec_cells_eq _ _ _ _ same).symm.trans placed.executable
    · intro pos cpu exec
      have same (j : Nat) (fits : j < byteLength (codeBytes i) + 2) :=
        env.schedule.preserves pos cpu _ (held j fits)
      exact (canExec_cells_eq _ _ _ _ same).symm.trans exec
  obtain ⟨final, sail, related, stable⟩ := scheduled.to_sail certified scheduleCode env.ram rights board state
  exact ⟨raw, final, out, replay, seen, frame, .segment sail, related, stable, result⟩

private theorem scheduled_full {base : Addr} {c : Resources base} {s t : CPU} {trace : List (List Access)}
    (path : Native (clipped c) s trace t) (env : c.Environment)
    (tick : Nat) {machine : Machine} {full current : CPU}
    (small : s = view (scope base c.cpu) full) (board : ScalarBoard machine) (state : StateAgrees machine current)
    (agree : BorrowAgreement (scope base c.cpu).protected full current) :
    ∃ raw final out, FullPath base full trace raw ∧ t = view (scope base c.cpu) raw ∧
      (∀ p, ¬(scope base c.cpu).exclusive p → raw.mem.cells p = full.mem.cells p) ∧
      SailPath env.schedule base tick machine current trace final out ∧ StateAgrees final out ∧
      SystemRegistersAgree machine final ∧ BorrowAgreement (scope base c.cpu).protected raw out := by
  induction path generalizing tick machine full current with
  | empty =>
    exact ⟨full, machine, current, .empty _, small, fun _ _ => rfl,
      .empty _ _ _, state, fun _ _ => rfl, agree⟩
  | segment ctx verified run =>
    obtain ⟨raw, final, out, replay, seen, frame, path, state, stable, related⟩ :=
      realize_segment_full run verified ctx small env tick agree board state
    exact ⟨raw, final, out, .segment replay, seen, frame, path, state, stable, related⟩
  | inverse ctx here run =>
    obtain ⟨raw, final, out, replay, seen, frame, path, state, stable, related⟩ :=
      restore_enclosing (fun p h => inverse_held here p h)
        ((clipped c).permissions.preserved ctx.permissions) run small tick agree env.ram board state
    exact ⟨raw, final, out, .inverse replay, seen, frame, .inverse path, state, stable, related⟩
  | @append s middle out head tail _ _ ihFirst ihLast =>
    obtain ⟨mid, mMid, running, firstFull, seen, firstFrame, first, midState, midStable, midRelated⟩ :=
      ihFirst tick small board state agree
    obtain ⟨raw, mFinal, final, lastFull, lastSeen, lastFrame, last, lastState, lastStable, lastRelated⟩ :=
      ihLast (tick + head.length) seen (board.of_system midStable) midState midRelated
    exact ⟨raw, mFinal, final, .append firstFull lastFull, lastSeen,
      fun p h => (lastFrame p h).trans (firstFrame p h), .append first last,
      lastState, midStable.trans lastStable, lastRelated⟩

def Executed {base : Addr} (c : Resources base) (env : c.Environment)
    (events : List (List Access)) (out : CPU) : Prop :=
  SailExecution env events out ∧
    ∃ serial, FullPath base c.cpu events serial ∧
      ∀ p, ¬(scope base c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p

theorem realize {base : Addr} (c : Resources base) (env : c.Environment) {out : CPU}
    {events : List (List Access)}
    (path : Native (clipped c) (clipped c).cpu events out) (result : SerialResult (clipped c) out) :
    ∃ actual, Executed c env events actual ∧ Result c actual ∧
      ∀ e ∈ events, ∀ a ∈ e.map memoryEvent, CallAccess (scope base c.cpu) a := by
  obtain ⟨serial, final, actual, whole, seen, unchanged, execution, physical, system, agrees⟩ :=
    scheduled_full path env 0 rfl env.board env.initial (BorrowAgreement.refl _ _)
  have reg (r : Reg) : actual.reg r = out.reg r := by rw [seen]; simp only [CPU.reg, agrees.registers, view_regs]
  have value : outputValue c.cpu serial = reference (inputValue c.cpu) := by
    have small := result.value
    rw [seen] at small
    change (coefficients (view (scope base c.cpu) serial).mem (layout c.cpu).output).values =
      reference (coefficients (view (scope base c.cpu) c.cpu).mem (layout c.cpu).input).bytes at small
    simpa only [coefficients, readLimbs_view] using small
  refine ⟨actual, ⟨⟨final, execution, physical, system⟩, serial, whole, unchanged⟩,
    ⟨(output_agreement (clipped c) agrees).symm.trans value, (reg _).trans result.code,
      agrees.pc.symm.trans ?_, (reg _).trans result.stack, (reg _).trans result.link,
      fun r present => (reg r).trans (result.kept r present),
      fun p held stack output => (agrees.memory p held).symm.trans (unchanged p (fun h => h.elim output stack))⟩, ?_⟩
  · have ret := result.returns
    simpa only [seen, view_pc] using ret
  · intro e hit a present
    obtain ⟨original, member, rfl⟩ := List.mem_map.mp present
    exact path.borrowed e hit original member

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Resources
  Environment := Resources.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => scope base c.cpu
  accesses := List.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick s := env.permitted tick s
  result := Result
  stepBound := fun _ => instructionBound
  scheduled := Executed
  costed := fun c env _ events out cost => Executed c env events out ∧ cost = events.length
  samePublic := fun c d => Public c.cpu d.cpu

namespace bls_fp2_inverse

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨_, _, events, bound, path, _, facts, _⟩ := paired (clipped c) (clipped c) ⟨rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨out, scheduled, result, permitted⟩ := realize c env path facts
    exact ⟨out, events, scheduled, bound, result, permitted⟩
  · intro base c d envC envD same _
    obtain ⟨_, _, events, _, nativeC, nativeD, valueC, valueD⟩ := paired (clipped c) (clipped d) ⟨same.pc, same.stack, same.input, same.output, same.link⟩
    obtain ⟨outC, runC, _, _⟩ := realize c envC nativeC valueC
    obtain ⟨outD, runD, _, _⟩ := realize d envD nativeD valueD
    exact ⟨outC, outD, events, events.length, ⟨runC, rfl⟩, ⟨runD, rfl⟩⟩
  · intro base c env profile events out cost proof
    exact proof.1

#print axioms equal

end bls_fp2_inverse
end Crypto.BlsFp2Inverse.RISCV64
