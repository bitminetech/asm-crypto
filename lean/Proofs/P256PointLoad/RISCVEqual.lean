import Proofs.P256PointLoad.RISCVAmbient
import Proofs.P256PointLoad.RISCVPlatform

namespace Crypto.P256.PointLoad.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access Reg BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (frameSlot within_scope)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_regs view_pc restricted_read8 restricted_read64 restricted_exec restore_replay)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay)
open Crypto.ARM64.Imported (canExec_cells_eq read8_of_cell)
open Crypto.Keccak256 (byteLength)

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

structure Resources.Environment {base : Addr} (c : Resources base) extends (clipped c).Environment where
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu

structure Outcome {base : Addr} (c : Resources base) (out : CPU) : Prop where
  returns : out.pc = c.cpu.reg 1
  stack : out.reg 2 = c.cpu.reg 2
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  platform : ∀ r, r = 3#5 ∨ r = 4#5 → out.reg r = c.cpu.reg r
  frame : ∀ p, (borrowScope base c.cpu).shared p → out.mem.cells p = c.cpu.mem.cells p
  functional : match ethlibReference (bytesAt c.cpu.mem (inputAt c.cpu).base) with
    | none => out.reg 10 = 5#64
    | some expected => out.reg 10 = 0#64 ∧ output_bytes out.mem (outputAt c.cpu).base = expected

inductive FullPath (base : Addr) : CPU → List (List Access) → CPU → Prop where
  | empty (s : CPU) : FullPath base s [] s
  | segment {i : Image} {s t : CPU} {trace : List (List Access)}
      (path : Replay i.bytes (i.address base) s trace t) : FullPath base s trace t
  | append {s m t : CPU} {a b : List (List Access)} (first : FullPath base s a m)
      (last : FullPath base m b t) : FullPath base s (a ++ b) t

private theorem realize_segment_full {base : Addr} {c : Resources base} {i : Image}
    {s t full current : CPU} {events : List (List Access)}
    (path : Replay i.bytes (i.address base) s events t)
    (mapping : ImageMap base s) (permission : Crypto.HMACSHA256.RISCV64.ScopedPermissions (borrowScope base c.cpu) s.mem)
    (small : s = view (borrowScope base c.cpu) full)
    (env : c.Environment) (tick : Nat)
    (agree : BorrowAgreement (borrowScope base c.cpu).protected full current)
    {machine : Machine} (board : ScalarBoard machine) (state : StateAgrees machine current) :
    ∃ raw final out, Replay i.bytes (i.address base) full events raw ∧ t = view (borrowScope base c.cpu) raw ∧
      (∀ p, ¬(borrowScope base c.cpu).exclusive p → raw.mem.cells p = full.mem.cells p) ∧
      SailPath env.schedule tick machine current events final out ∧ StateAgrees final out ∧
      SystemRegistersAgree machine final ∧ BorrowAgreement (borrowScope base c.cpu).protected raw out := by
  have rights := path.borrowed_accesses permission
  obtain ⟨raw, replay, seen, frame⟩ := restore_replay path full small
  have held := resources_code_held c i
  obtain ⟨out, scheduled, result⟩ := replay.scheduled env.schedule tick agree
    (fun e he a ha => within_scope (rights e he a ha)) (fun j h => held j (by omega))
  have placed : ChunkCodePlacement i.bytes (i.address base) full.mem := by
    refine ⟨(c.placement i).window, ?_, i.verified.packed⟩
    rw [← restricted_exec held]
    change (view (borrowScope base c.cpu) full).mem.canExec (i.address base) _ = true
    rw [← small]
    exact mapping.executable i
  have scheduleCode : ScheduledCode env.schedule i.bytes (i.address base) current := by
    refine ⟨?_, ⟨placed.window, ?_, placed.packed⟩, fun off fits => held off (by omega), ?_⟩
    · intro j fits
      have same := agree.memory _ (held j (by omega))
      have code := mapping.code i j fits
      change UInt8.ofBitVec (s.mem.read8 (i.address base + BitVec.ofNat 64 j)) = _ at code
      rw [small, view_mem, restricted_read8] at code
      exact (congrArg UInt8.ofBitVec (read8_of_cell _ same.symm)).trans code
    · have same (j : Nat) (fits : j < byteLength i.bytes + 2) := agree.memory _ (held j fits)
      exact (canExec_cells_eq _ _ _ _ same).symm.trans placed.executable
    · intro pos cpu exec
      have same (j : Nat) (fits : j < byteLength i.bytes + 2) :=
        env.schedule.preserves pos cpu _ (held j fits)
      exact (canExec_cells_eq _ _ _ _ same).symm.trans exec
  obtain ⟨final, sail, related, stable⟩ := scheduled.to_sail i.verified scheduleCode env.ram rights board state
  exact ⟨raw, final, out, replay, seen, frame, .segment sail, related, stable, result⟩

private theorem scheduled_full {base : Addr} {c : Resources base} {s t : CPU} {trace : List (List Access)}
    (path : Native (clipped c) s trace t) (env : c.Environment)
    (tick : Nat) {machine : Machine} {full current : CPU}
    (small : s = view (borrowScope base c.cpu) full) (board : ScalarBoard machine) (state : StateAgrees machine current)
    (agree : BorrowAgreement (borrowScope base c.cpu).protected full current) :
    ∃ raw final out, FullPath base full trace raw ∧ t = view (borrowScope base c.cpu) raw ∧
      (∀ p, ¬(borrowScope base c.cpu).exclusive p → raw.mem.cells p = full.mem.cells p) ∧
      SailPath env.schedule tick machine current trace final out ∧ StateAgrees final out ∧
      SystemRegistersAgree machine final ∧ BorrowAgreement (borrowScope base c.cpu).protected raw out := by
  induction path generalizing tick machine full current with
  | nil =>
    exact ⟨full, machine, current, .empty _, small, fun _ _ => rfl,
      .nil _ _ _, state, fun _ _ => rfl, agree⟩

  | @segment i s t events geometry run =>
    have perm := (clipped c).permissions.preserved geometry.permissions
    obtain ⟨raw, final, out, replay, seen, frame, path, state, stable, related⟩ :=
      realize_segment_full (i := i) run geometry.image perm small env tick agree board state
    exact ⟨raw, final, out, .segment replay, seen, frame, path, state, stable, related⟩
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
  (∃ final, SailPath env.schedule 0 env.machine c.cpu events final out ∧
    StateAgrees final out ∧ SystemRegistersAgree env.machine final) ∧
    ∃ serial, FullPath base c.cpu events serial ∧
      ∀ p, ¬(borrowScope base c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p


theorem realize_full {base : Addr} (c : Resources base) (env : c.Environment)
    {out : CPU} {events : List (List Access)} (run : Native (clipped c) (clipped c).cpu events out)
    (result : OrdinaryReturn (clipped c) out) :
    ∃ actual, Executed c env events actual ∧ Outcome c actual ∧
      ∀ e ∈ events, ∀ a ∈ e.map memoryEvent, CallAccess (borrowScope base c.cpu) a := by
  obtain ⟨raw, final, actual, whole, seen, unchanged, scheduled, state, system, agrees⟩ :=
    scheduled_full (c := c) run env 0 (full := c.cpu) rfl env.board env.initial (BorrowAgreement.refl _ _)
  obtain ⟨_, frame⟩ := result.frame
  have reg (r : Reg) : actual.reg r = out.reg r := by rw [seen]; simp only [CPU.reg, agrees.registers, view_regs]
  have cells (p : Addr) (shared : (borrowScope base c.cpu).shared p) :
      actual.mem.cells p = c.cpu.mem.cells p :=
    (agrees.memory p (.inl shared)).symm.trans (unchanged p (fun w => c.separated p w shared))
  refine ⟨actual, ⟨⟨final, scheduled, state, system⟩, raw, whole, unchanged⟩,
    ⟨?_, (reg 2).trans frame.stack, fun i => (reg _).trans (frame.restored i),
      fun r h => (reg r).trans (run.platform r h), cells, ?_⟩, ?_⟩
  · have pc := frame.pc
    rw [seen, view_pc] at pc
    exact agrees.pc.symm.trans pc
  · have key : bytesAt (clipped c).cpu.mem (inputAt c.cpu).base = bytesAt c.cpu.mem (inputAt c.cpu).base := by
      change bytesAt (view (borrowScope base c.cpu) c.cpu).mem _ = _
      simp only [bytesAt, AES128GHASH.RV64.octets, view_mem, restricted_read8]
    have value : output_bytes out.mem (outputAt c.cpu).base = output_bytes actual.mem (outputAt c.cpu).base := by
      have output := output_agreement (clipped c) agrees
      change output_bytes raw.mem (outputAt c.cpu).base = output_bytes actual.mem (outputAt c.cpu).base at output
      rw [seen, ← output]
      simp only [output_bytes, Crypto.P256.ModAdd.ARM64.readLimbs, view_mem, restricted_read64]
    rw [← reference_is_ethlib, reg 10, ← value, ← key]
    exact result.functional
  · intro step member access present
    obtain ⟨a, occurs, rfl⟩ := List.mem_map.mp present
    exact run.borrowed step member a occurs

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Resources
  Environment := Resources.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => borrowScope base c.cpu
  accesses := List.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick cpu := env.permitted tick cpu
  result := Outcome
  stepBound _ := 2800
  scheduled := fun c env events out => Executed c env events out
  costed := fun c env _ events out cost => Executed c env events out ∧ cost = events.length
  samePublic := fun a b => SamePublic (clipped a) (clipped b)

namespace p256_point_load

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨events, _, _, run, _, result, _, limit⟩ := paired (a := clipped c) (b := clipped c) ⟨rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨actual, ret, proved, borrowed⟩ := realize_full c env run result
    exact ⟨actual, events, ret, limit, proved, borrowed⟩
  · intro base a b envA envB same _
    obtain ⟨events, _, _, left, right, valueA, valueB, _⟩ := paired same
    obtain ⟨outA, runA, _, _⟩ := realize_full a envA left valueA
    obtain ⟨outB, runB, _, _⟩ := realize_full b envB right valueB
    exact ⟨outA, outB, events, events.length, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩
  · intro base c env profile events out cost execution
    exact execution.1

#print axioms equal

end p256_point_load

end Crypto.P256.PointLoad.RISCV64
