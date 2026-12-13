import Proofs.BlsPsi.RISCVBound
import Proofs.BlsG2Affine.RISCVAmbient
import Proofs.BlsFp6Mul.RISCVViewReplay

namespace Crypto.BlsPsi.RISCV64

open Crypto.Baseline
open Crypto.BlsPsi2 (readCoordinate readPoint)
open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (Replay CheckedSailImage)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset canExec_cells_eq read8_of_cell)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_register restrictMem restricted_scope restricted_read8
  restricted_read64 restricted_read restricted_write restricted_exec)
open Crypto.BlsFpMul.RISCV64 (readLimbs)

set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

theorem limbs_view (sc : BorrowScope) (m : Arm64.Memory) (p : Addr) :
    readLimbs (restrictMem sc m) p = readLimbs m p := by
  simp only [readLimbs, restricted_read64]

theorem coordinate_view (sc : BorrowScope) (s : CPU) (p : Addr) :
    readCoordinate (view sc s).mem p = readCoordinate s.mem p := by
  simp only [readCoordinate, view_mem, Crypto.BlsFp6Neg.readFp2, Crypto.BlsFpNeg.ARM64.readWords, restricted_read64]

theorem original_view (sc : BorrowScope) (s : CPU) :
    originalPoint (view sc s) = originalPoint s := by
  simp only [originalPoint, pointArea, view_register, view_mem, readPoint, Crypto.BlsFp6Neg.readFp6, Crypto.BlsFp6Neg.gatherFp6, Crypto.BlsFp6Neg.readFp2, Crypto.BlsFpNeg.ARM64.readWords, restricted_read64]

noncomputable def clip {base : Addr} (c : Caller base) : Invocation base := by
  let sc := scope base c.cpu
  have held (i : Image) (j : Nat) (fits : j < byteLength i.bytes + 2) :
      sc.protected (i.address c.cpu base + BitVec.ofNat 64 j) :=
    .inl (.inl ⟨i, caller_region_contains_offset (i.extent c.cpu base) (c.mapped.sail i).window.noWrap j fits⟩)
  have readByte (p : Addr) (h : sc.protected p) (r : c.cpu.mem.canRead p 1 = true) :
      (restrictMem sc c.cpu.mem).canRead p 1 = true := by
    apply Eq.trans (restricted_read (p := p) (n := 1) ?_) r
    intro j fit
    obtain rfl : j = 0 := by omega
    simpa using h
  have writeByte (p : Addr) (h : sc.exclusive p) (r : c.cpu.mem.canWrite p 1 = true) :
      (restrictMem sc c.cpu.mem).canWrite p 1 = true := by
    apply Eq.trans (restricted_write (p := p) (n := 1) ?_) r
    intro j fit
    obtain rfl : j = 0 := by omega
    simpa using h
  refine {
    c with
    cpu := view sc c.cpu
    mapped := ?_
    permissions := restricted_scope sc c.cpu.mem
    readPoint := fun p h => readByte p (.inl (.inr (.inr h))) (c.readPoint p h)
    writeResult := fun p h => writeByte p (.inl h) (c.writeResult p h)
    readStack := fun p h => readByte p (.inr (.inr h)) (c.readStack p h)
    writeStack := fun p h => writeByte p (.inr h) (c.writeStack p h)
    readConstants := fun p h => readByte p (.inl (.inr (.inl h))) (c.readConstants p h)
    canonical := ?_
    xMultiplierValue := by simpa only [coordinate_view] using c.xMultiplierValue
    yMultiplierValue := by simpa only [coordinate_view] using c.yMultiplierValue
    oneValue := by simpa only [view_mem, limbs_view, restricted_read64] using c.oneValue
    mulModulus := fun op => by simpa only [view_mem, limbs_view, restricted_read64] using c.mulModulus op
    mulInverse := by simpa only [view_mem, limbs_view, restricted_read64] using c.mulInverse
    negateModulus := by simpa only [view_mem, limbs_view, restricted_read64] using c.negateModulus
    exponentMatch := by simpa only [view_mem, limbs_view, restricted_read64] using c.exponentMatch
    affineOneMatch := by simpa only [view_mem, limbs_view, restricted_read64] using c.affineOneMatch
    affinePoolMatch := by simpa only [view_mem, limbs_view, restricted_read64] using c.affinePoolMatch
    affineInverseMatch := by simpa only [view_mem, limbs_view, restricted_read64] using c.affineInverseMatch
    inverseAddMatch := by simpa only [view_mem, limbs_view, restricted_read64] using c.inverseAddMatch
    inverseNegateMatch := by simpa only [view_mem, limbs_view, restricted_read64] using c.inverseNegateMatch
    multiplyModulus := fun op => by simpa only [view_mem, limbs_view, restricted_read64] using c.multiplyModulus op
    multiplyInverse := by simpa only [view_mem, limbs_view, restricted_read64] using c.multiplyInverse
    squareModulus := fun op => by simpa only [view_mem, limbs_view, restricted_read64] using c.squareModulus op
    squareInverse := by simpa only [view_mem, limbs_view, restricted_read64] using c.squareInverse }
  · refine ⟨?_, ?_, ?_⟩
    · intro i j fits
      change UInt8.ofBitVec ((restrictMem sc c.cpu.mem).read8 (i.address c.cpu base + BitVec.ofNat 64 j)) = _
      rw [restricted_read8]
      exact c.mapped.loaded i j fits
    · intro i
      exact ⟨(c.mapped.grants i).align, (restricted_exec fun j fit => held i j (by omega)).trans
        (c.mapped.grants i).executable⟩
    · intro i
      exact ⟨(c.mapped.sail i).window, (restricted_exec (held i)).trans
        (c.mapped.sail i).executable, (c.mapped.sail i).packed⟩
  · change BlsG2Neg.Valid (originalPoint (view sc c.cpu))
    rw [original_view]
    exact c.canonical

@[simp] theorem scope_clip {base : Addr} (c : Caller base) :
    scope base (clip c).cpu = scope base c.cpu := rfl

structure Caller.Environment {base : Addr} (c : Caller base) where
  schedule : MemorySchedule (scope base c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick s, EnvironmentAccess (scope base c.cpu) (event tick s)
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu
  ram : ∀ p, (scope base c.cpu).protected p → RAMWindow p 1

inductive FullPath (base : Addr) (start : CPU) : CPU → List (List Access) → CPU → Prop where
  | nil (s : CPU) : FullPath base start s [] s
  | affine {anchor s t events} (entry : anchor.pc = Child.affine.base base)
      (run : Crypto.BlsG2Affine.RISCV64.Ambient.FullPath anchor s events t) :
      FullPath base start s events t
  | segment {s t events} (i : Image)
      (run : Replay i.bytes (i.address start base) s events t) :
      FullPath base start s events t
  | append {s mid t a b} (first : FullPath base start s a mid) (last : FullPath base start mid b t) :
      FullPath base start s (a ++ b) t

structure Retirement {base : Addr} (c : Caller base) (serialStart clippedOut : CPU)
    (events : List (List Access)) (machine : Machine) (serialOut actualOut : CPU) (final : Machine) : Prop where
  raw : FullPath base c.cpu serialStart events serialOut
  clipped : clippedOut = view (scope base c.cpu) serialOut
  frame : ∀ p, ¬(scope base c.cpu).exclusive p → serialOut.mem.cells p = serialStart.mem.cells p
  agrees : StateAgrees final actualOut
  stable : SystemRegistersAgree machine final
  related : BorrowAgreement (scope base c.cpu).protected serialOut actualOut

theorem Retirement.append {base : Addr} {c : Caller base} {start p t s s' x x' : CPU}
    {a b : List (List Access)} {m mid finish : Machine}
    (first : Retirement c start p a m s x mid) (last : Retirement c s t b mid s' x' finish) :
    Retirement c start t (a ++ b) m s' x' finish :=
  ⟨.append first.raw last.raw, last.clipped, fun p away => (last.frame p away).trans (first.frame p away),
    last.agrees, first.stable.trans last.stable, last.related⟩

private theorem physical_code {base : Addr} {c : Caller base} {s serial actual : CPU} (i : Image)
    (ctx : Context (clip c) s) (seen : s = view (scope base c.cpu) serial)
    (same : BorrowAgreement (scope base c.cpu).protected serial actual) :
    Crypto.P256.ModAdd.RISCV64.Linked.Loaded i.bytes (i.address c.cpu base) actual.mem ∧
    ChunkCodePlacement i.bytes (i.address c.cpu base) actual.mem := by
  have held (j : Nat) (fit : j < byteLength i.bytes + 2) :
      (scope base c.cpu).protected (i.address c.cpu base + BitVec.ofNat 64 j) := image_held (clip c) i j fit
  have old := (ctx.mapped.sail i).executable
  rw [seen] at old
  change (restrictMem (scope base c.cpu) serial.mem).canExec (i.address c.cpu base) (byteLength i.bytes + 2) = true at old
  rw [restricted_exec held] at old
  refine ⟨?_, ⟨(c.mapped.sail i).window, ?_, (c.mapped.sail i).packed⟩⟩
  · intro j fits
    have code := ctx.mapped.loaded i j fits
    rw [seen] at code
    change UInt8.ofBitVec ((restrictMem (scope base c.cpu) serial.mem).read8
      (i.address c.cpu base + BitVec.ofNat 64 j)) = _ at code
    rw [restricted_read8] at code
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (same.memory _ (held j (by omega))).symm)).trans code
  · exact (canExec_cells_eq _ _ _ _ (fun j fit => same.memory _ (held j fit))).symm.trans old

theorem segment_actual {base : Addr} {c : Caller base} {s t serial actual : CPU}
    {events : List (List Access)} (i : Image) (path : Replay i.bytes (i.address c.cpu base) s events t)
    (checked : CheckedSailImage i.bytes)
    (ctx : Context (clip c) s) (env : c.Environment) (tick : Nat)
    (seen : s = view (scope base c.cpu) serial)
    (same : BorrowAgreement (scope base c.cpu).protected serial actual)
    {machine : Machine} (board : ScalarBoard machine) (state : StateAgrees machine actual) :
    ∃ final out physical, Crypto.P256.ModAdd.RISCV64.Linked.SailRun env.schedule tick machine actual events final out ∧
      Retirement c serial t events machine physical out final := by
  obtain ⟨physical, raw, aligned, frame⟩ := Crypto.BlsFp6Mul.RISCV64.restore_replay path serial seen
  have held (j : Nat) (fit : j < byteLength i.bytes + 2) :
      (scope base c.cpu).protected (i.address c.cpu base + BitVec.ofNat 64 j) := image_held (clip c) i j fit
  have borrowed := path.borrowed_accesses ctx.authority
  obtain ⟨out, scheduled, related⟩ := raw.scheduled env.schedule tick same
    (fun e he a ha => within_scope (borrowed e he a ha)) (fun j h => held j (by omega))
  obtain ⟨loaded, place⟩ := physical_code i ctx seen same
  have code : ScheduledCode env.schedule i.bytes (i.address c.cpu base) actual := by
    refine ⟨loaded, place, fun j fit => held j (by omega), ?_⟩
    intro atTick cpu exec
    exact (canExec_cells_eq _ _ _ _ (fun j fit => env.schedule.preserves atTick cpu _ (held j fit))).symm.trans exec
  obtain ⟨m, retired, final, stable⟩ := scheduled.to_sail checked code env.ram borrowed board state
  exact ⟨m, out, physical, retired, ⟨.segment i raw, aligned, frame, final, stable, related⟩⟩

end Crypto.BlsPsi.RISCV64
