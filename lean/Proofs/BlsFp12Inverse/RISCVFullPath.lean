import Proofs.BlsFp6Inverse.RISCVFullPath
import Proofs.BlsFp12Inverse.RISCVEqual

namespace Crypto.BlsFp12Inverse.RISCV64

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
  | inverse {s t : CPU} {trace : List (List Access)}
      (path : Crypto.BlsFp6Inverse.RISCV64.FullPath (nested origin) s trace t) : FullPath origin s trace t
  | append {s m t : CPU} {a b : List (List Access)} (first : FullPath origin s a m)
      (last : FullPath origin m b t) : FullPath origin s (a ++ b) t

private theorem nested_pc {a b : CPU} (same : a.pc = b.pc) (delta : Int) :
    (BlsFp6Inverse.RISCV64.anchor a delta).pc = (BlsFp6Inverse.RISCV64.anchor b delta).pc :=
  congrArg (fun p => p + BitVec.ofInt 64 delta) same

private theorem multiply_pc {a b : CPU} (same : a.pc = b.pc) (image : BlsFp2MulStandard.RISCV64.Image) :
    image.addr a = image.addr b := by
  cases image <;> simp only [BlsFp2MulStandard.RISCV64.Image.addr, same]

private theorem add_pc {a b : CPU} (same : a.pc = b.pc) (image : BlsFp2AddStandard.RISCV64.ImageId) :
    image.addr a = image.addr b := by
  cases image <;> simp only [BlsFp2AddStandard.RISCV64.ImageId.addr, BlsFp2Add.RISCV64.calleeAddr, same]

private theorem subtract_pc {a b : CPU} (same : a.pc = b.pc) (image : BlsFp2SubStandard.RISCV64.ImageId) :
    image.addr a = image.addr b := by
  cases image <;> simp only [BlsFp2SubStandard.RISCV64.ImageId.addr, BlsFp2Sub.RISCV64.calleeAddr, same]

private theorem nonresidue_pc {a b : CPU} (same : a.pc = b.pc) (image : BlsFp2MulNrStandard.RISCV64.ImageId) :
    image.addr a = image.addr b := by
  cases image <;> simp only [BlsFp2MulNrStandard.RISCV64.ImageId.addr, same]

private theorem square_pc {a b : CPU} (same : a.pc = b.pc) (image : BlsFp2SquareStandard.RISCV64.Image) :
    image.addr a = image.addr b := by
  cases image <;> simp only [BlsFp2SquareStandard.RISCV64.Image.addr, same]

theorem rebase_inverse {a b s t : CPU} {trace : List (List Access)} (pc : a.pc = b.pc)
    (path : BlsFp6Inverse.RISCV64.FullPath a s trace t) :
    BlsFp6Inverse.RISCV64.FullPath b s trace t := by
  induction path with
  | nil => exact .nil _
  | @segment i _ _ _ run =>
    have eq : i.address a = i.address b := by
      cases i with
      | wrapper => exact pc
      | multiply i => exact multiply_pc (nested_pc pc _) i
      | add i => exact add_pc (nested_pc pc _) i
      | subtract i => exact subtract_pc (nested_pc pc _) i
      | nonresidue i => exact nonresidue_pc (nested_pc pc _) i
      | square i => exact square_pc (nested_pc pc _) i
      | inverse i =>
        exact congrArg (fun addr => BlsFp2Inverse.RISCV64.codeBase addr i)
          (nested_pc pc BlsFp6Inverse.riscvInverseDelta)
    exact .segment (i := i) (eq ▸ run)
  | inverse run =>
    have eq : BlsFp6Inverse.RISCV64.inverseBase a = BlsFp6Inverse.RISCV64.inverseBase b :=
      congrArg (fun q => q + BitVec.ofInt 64 BlsFp6Inverse.riscvInverseDelta) pc
    exact .inverse (eq ▸ run)
  | append _ _ h t => exact .append h t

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
      SailPath env (BlsFp6Inverse.RISCV64.inverseBase (nested c.cpu)) tick machine current events final out ∧ StateAgrees final out ∧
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
  exact ⟨raw, final, out, replay, seen, frame, .segment sail, related, stable, result⟩

theorem scheduled_full {base : Addr} {c : Invocation base} {s t : CPU} {trace : List (List Access)}
    (path : Native c s trace t) (env : MemorySchedule (scope c.cpu).protected)
    (ram : ∀ p, (scope c.cpu).protected p → RAMWindow p 1)
    (tick : Nat) {machine : Machine} {full current : CPU}
    (small : s = view (scope c.cpu) full) (board : ScalarBoard machine) (state : StateAgrees machine current)
    (agree : BorrowAgreement (scope c.cpu).protected full current) :
    ∃ raw final out, FullPath c.cpu full trace raw ∧ t = view (scope c.cpu) raw ∧
      (∀ p, ¬(scope c.cpu).exclusive p → raw.mem.cells p = full.mem.cells p) ∧
      SailPath env (BlsFp6Inverse.RISCV64.inverseBase (nested c.cpu)) tick machine current trace final out ∧ StateAgrees final out ∧
      SystemRegistersAgree machine final ∧ BorrowAgreement (scope c.cpu).protected raw out := by
  induction path generalizing tick machine full current with
  | nil =>
    exact ⟨full, machine, current, .nil _, small, fun _ _ => rfl,
      .nil _ _ _, state, fun _ _ => rfl, agree⟩
  | segment ctx ordinary run =>
    obtain ⟨raw, final, out, replay, seen, frame, path, state, stable, related⟩ :=
      realize_segment_full run (Image.verified ordinary) ctx small env ram tick agree board state
    exact ⟨raw, final, out, .segment replay, seen, frame, path, state, stable, related⟩
  | @inverse child _ _ _ entry ctx even canonical run =>
    obtain ⟨raw, final, out, replay, seen, frame, path, state, stable, related⟩ :=
      Crypto.BlsFp6Inverse.RISCV64.scheduled_full run env ram tick small board state agree
    change BlsFp6Inverse.RISCV64.SailPath env (BlsFp6Inverse.RISCV64.inverseBase child) tick machine current _ final out at path
    rw [inverse_constants_eq entry] at path
    exact ⟨raw, final, out, .inverse (rebase_inverse (a := child) entry.pc replay), seen, frame,
      .inverse path, state, stable, related⟩
  | @append s middle out head tail _ _ ihFirst ihLast =>
    obtain ⟨mid, mMid, running, firstFull, seen, firstFrame, first, midState, midStable, midRelated⟩ :=
      ihFirst tick small board state agree
    obtain ⟨raw, mFinal, final, lastFull, lastSeen, lastFrame, last, lastState, lastStable, lastRelated⟩ :=
      ihLast (tick + head.length) seen (board.of_system midStable) midState midRelated
    exact ⟨raw, mFinal, final, .append firstFull lastFull, lastSeen,
      fun p h => (lastFrame p h).trans (firstFrame p h), .append first last,
      lastState, midStable.trans lastStable, lastRelated⟩

end Crypto.BlsFp12Inverse.RISCV64
