import Proofs.BlsFp6Inverse.RISCVFullPath
import Proofs.BlsFp12MulStandard.RISCVEqual

namespace Crypto.BlsFp12MulStandard.RISCV64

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

inductive FullPath (origin : CPU) : CPU → List (List Access) → CPU → Prop where
  | nil (s : CPU) : FullPath origin s [] s
  | segment {i : Image} {s t : CPU} {trace : List (List Access)}
      (path : Replay i.bytes (i.address origin) s trace t) : FullPath origin s trace t
  | append {s m t : CPU} {a b : List (List Access)} (first : FullPath origin s a m)
      (last : FullPath origin m b t) : FullPath origin s (a ++ b) t

open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)

private theorem sail_append {scope : BorrowScope} {env : MemorySchedule scope.protected}
    {tick : Nat} {m n k : Machine} {s t u : CPU} {x y : List (List Access)}
    (one : SailRun env tick m s x n t)
    (two : SailRun env (tick + x.length) n t y k u) :
    SailRun env tick m s (x ++ y) k u := by
  induction one with
  | nil => exact two
  | @cons tick m next final s out op ast events decoded projection executed _ ih =>
    have rest : SailRun env (tick + 1 + events.length) final out y k u := by
      simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm events.length 1] using two
    exact .cons decoded projection executed (ih rest)

private theorem realize_segment_full {base : Addr} {c : Invocation base} {i : Image}
    {s t full current : CPU} {events : List (List Access)}
    (path : Replay i.bytes (i.address c.cpu) s events t)
    (certified : CheckedSailImage i.bytes) (context : Context c s)
    (small : s = view (scope c.cpu) full)
    (env : MemorySchedule (scope c.cpu).protected)
    (ram : ∀ p, (scope c.cpu).protected p → RAMWindow p 1) (tick : Nat)
    (agree : BorrowAgreement (scope c.cpu).protected full current)
    {machine : Machine} (board : ScalarBoard machine) (state : StateAgrees machine current) :
    ∃ raw final out, Replay i.bytes (i.address c.cpu) full events raw ∧ t = view (scope c.cpu) raw ∧
      (∀ p, ¬(scope c.cpu).exclusive p → raw.mem.cells p = full.mem.cells p) ∧
      SailRun env tick machine current events final out ∧ StateAgrees final out ∧
      SystemRegistersAgree machine final ∧ BorrowAgreement (scope c.cpu).protected raw out := by
  have rights := path.borrowed_accesses (c.permissions.preserved context.permissions)
  obtain ⟨raw, replay, seen, frame⟩ := restore_replay path full small
  have held := image_held c i
  obtain ⟨out, scheduled, result⟩ := replay.scheduled env tick agree
    (fun e he a ha => within_scope (rights e he a ha)) (fun j h => held j (by omega))
  have placed : ChunkCodePlacement i.bytes (i.address c.cpu) full.mem := by
    apply widen_placement (sc := (scope c.cpu))
    refine ⟨(c.placement i).window, ?_, certified.packed⟩
    change (view (scope c.cpu) full).mem.canExec (i.address c.cpu) _ = true
    rw [← small]
    exact context.mapped.exec i
  have scheduleCode : ScheduledCode env i.bytes (i.address c.cpu) current := by
    refine ⟨?_, ⟨placed.window, ?_, placed.packed⟩, fun off fits => held off (by omega), ?_⟩
    · intro j fits
      have same := agree.memory _ (held j (by omega))
      have code := context.mapped.code i j fits
      change UInt8.ofBitVec (s.mem.read8 (i.address c.cpu + BitVec.ofNat 64 j)) = _ at code
      rw [small, view_mem, restricted_read8] at code
      exact (congrArg UInt8.ofBitVec (read8_of_cell _ same.symm)).trans code
    · have same (j : Nat) (fits : j < byteLength i.bytes + 2) := agree.memory _ (held j fits)
      exact (canExec_cells_eq _ _ _ _ same).symm.trans placed.executable
    · intro pos cpu exec
      have same (j : Nat) (fits : j < byteLength i.bytes + 2) :=
        env.preserves pos cpu _ (held j fits)
      exact (canExec_cells_eq _ _ _ _ same).symm.trans exec
  obtain ⟨final, sail, related, stable⟩ := scheduled.to_sail certified scheduleCode ram rights board state
  exact ⟨raw, final, out, replay, seen, frame, sail, related, stable, result⟩

theorem scheduled_full {base : Addr} {c : Invocation base} {s t : CPU} {trace : List (List Access)}
    (path : Native c s trace t) (env : MemorySchedule (scope c.cpu).protected)
    (ram : ∀ p, (scope c.cpu).protected p → RAMWindow p 1)
    (tick : Nat) {machine : Machine} {full current : CPU}
    (small : s = view (scope c.cpu) full) (board : ScalarBoard machine) (state : StateAgrees machine current)
    (agree : BorrowAgreement (scope c.cpu).protected full current) :
    ∃ raw final out, FullPath c.cpu full trace raw ∧ t = view (scope c.cpu) raw ∧
      (∀ p, ¬(scope c.cpu).exclusive p → raw.mem.cells p = full.mem.cells p) ∧
      SailRun env tick machine current trace final out ∧ StateAgrees final out ∧
      SystemRegistersAgree machine final ∧ BorrowAgreement (scope c.cpu).protected raw out := by
  induction path generalizing tick machine full current with
  | nil =>
    exact ⟨full, machine, current, .nil _, small, fun _ _ => rfl,
      .nil _ _ _, state, fun _ _ => rfl, agree⟩
  | segment ctx run =>
    obtain ⟨raw, final, out, replay, seen, frame, path, state, stable, related⟩ :=
      realize_segment_full run Image.verified ctx small env ram tick agree board state
    exact ⟨raw, final, out, .segment replay, seen, frame, path, state, stable, related⟩
  | @append s middle out head tail _ _ ihFirst ihLast =>
    obtain ⟨mid, mMid, running, firstFull, seen, firstFrame, first, midState, midStable, midRelated⟩ :=
      ihFirst tick small board state agree
    obtain ⟨raw, mFinal, final, lastFull, lastSeen, lastFrame, last, lastState, lastStable, lastRelated⟩ :=
      ihLast (tick + head.length) seen (board.of_system midStable) midState midRelated
    exact ⟨raw, mFinal, final, .append firstFull lastFull, lastSeen,
      fun p h => (lastFrame p h).trans (firstFrame p h), sail_append first last,
      lastState, midStable.trans lastStable, lastRelated⟩

end Crypto.BlsFp12MulStandard.RISCV64
