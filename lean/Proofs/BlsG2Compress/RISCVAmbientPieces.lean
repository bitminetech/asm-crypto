import Proofs.BlsG2Compress.RISCVNative
import Proofs.BlsG2Affine.RISCVAmbient
import Proofs.BlsFp6Mul.RISCVViewReplay

namespace Crypto.BlsG2Compress.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset canExec_cells_eq read8_of_cell)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem restricted_scope restricted_read8 restricted_read64
  restricted_read restricted_write restricted_exec)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.Poly1305.RISCV64 (Op decodeChunk)

set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

theorem limbs_view (sc : BorrowScope) (m : Arm64.Memory) (p : Addr) :
    readLimbs (restrictMem sc m) p = readLimbs m p := by
  simp only [readLimbs, restricted_read64]

theorem point_view (sc : BorrowScope) (s : CPU) : point (view sc s) = point s := by
  unfold point input Crypto.BlsFp6Neg.readFp6 Crypto.BlsFp6Neg.gatherFp6
    Crypto.BlsFp6Neg.readFp2 Crypto.BlsFpNeg.ARM64.readWords
  simp only [Crypto.BlsFp6Mul.RISCV64.view_mem, Crypto.BlsFp6Mul.RISCV64.view_register, restricted_read64]

noncomputable def clip {base : Addr} (c : Caller base) : Invocation base := by
  let sc := scope base c.cpu
  have held (i : Image) (j : Nat) (fits : j < byteLength i.bytes + 2) :
      sc.protected (i.address base c.cpu + BitVec.ofNat 64 j) :=
    .inl (.inl ⟨i, caller_region_contains_offset _ (c.validCode i) j fits⟩)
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
    loaded := ?_
    placement := ?_
    readInput := fun p h => readByte p (.inl (.inr (.inr h))) (c.readInput p h)
    readOutput := fun p h => readByte p (.inr (.inl h)) (c.readOutput p h)
    writeOutput := fun p h => writeByte p (.inl h) (c.writeOutput p h)
    readFrame := fun p h => readByte p (.inr (.inr h)) (c.readFrame p h)
    writeFrame := fun p h => writeByte p (.inr h) (c.writeFrame p h)
    readConstants := fun p h => readByte p (.inl (.inr (.inl h))) (c.readConstants p h)
    canonical := ?_
    affineConstants := ?_
    permissions := restricted_scope sc c.cpu.mem }
  · intro i j fits
    change UInt8.ofBitVec ((restrictMem sc c.cpu.mem).read8 (i.address base c.cpu + BitVec.ofNat 64 j)) = _
    rw [restricted_read8]
    exact c.loaded i j fits
  · intro i
    exact ⟨(c.placement i).window, (restricted_exec (held i)).trans (c.placement i).executable, (c.placement i).packed⟩
  · simpa only [point_view] using c.canonical
  · have known := c.affineConstants
    exact {
      known with
      signModulus := by simpa only [Crypto.BlsFp6Mul.RISCV64.view_mem, limbs_view] using known.signModulus
      signInverse := by simpa only [Crypto.BlsFp6Mul.RISCV64.view_mem, restricted_read64] using known.signInverse
      exponentValue := by simpa only [Crypto.BlsFp6Mul.RISCV64.view_mem, limbs_view] using known.exponentValue
      oneValue := by simpa only [Crypto.BlsFp6Mul.RISCV64.view_mem, limbs_view] using known.oneValue
      modulusValue := by simpa only [Crypto.BlsFp6Mul.RISCV64.view_mem, limbs_view] using known.modulusValue
      inverseValue := by simpa only [Crypto.BlsFp6Mul.RISCV64.view_mem, restricted_read64] using known.inverseValue
      inverseAddMatch := by simpa only [Crypto.BlsFp6Mul.RISCV64.view_mem, limbs_view] using known.inverseAddMatch
      inverseNegateMatch := by simpa only [Crypto.BlsFp6Mul.RISCV64.view_mem, limbs_view] using known.inverseNegateMatch
      multiplyModulus := fun op => by
        simpa only [Crypto.BlsFp6Mul.RISCV64.view_mem, limbs_view] using known.multiplyModulus op
      multiplyInverse := by simpa only [Crypto.BlsFp6Mul.RISCV64.view_mem, restricted_read64] using known.multiplyInverse
      squareModulus := fun op => by
        simpa only [Crypto.BlsFp6Mul.RISCV64.view_mem, limbs_view] using known.squareModulus op
      squareInverse := by simpa only [Crypto.BlsFp6Mul.RISCV64.view_mem, restricted_read64] using known.squareInverse
    }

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
  | wrapper {s t events} (run : Crypto.P256.ModAdd.RISCV64.Linked.Replay riscvInstructions base s events t) :
      FullPath base start s events t
  | affine {anchor s t events} (entry : anchor.pc = Callee.affine.base base)
      (run : Crypto.BlsG2Affine.RISCV64.Ambient.FullPath anchor s events t) :
      FullPath base start s events t
  | field {s t events ops} (i : Image)
      (run : Crypto.Poly1305.RISCV64.Replay i.bytes (i.address base start) s ops events t) :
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
    Crypto.P256.ModAdd.RISCV64.Linked.Loaded i.bytes (i.address base c.cpu) actual.mem ∧
    ChunkCodePlacement i.bytes (i.address base c.cpu) actual.mem := by
  have held (j : Nat) (fit : j < byteLength i.bytes + 2) :
      (scope base c.cpu).protected (i.address base c.cpu + BitVec.ofNat 64 j) := code_held (clip c) i j fit
  have old := ctx.executable i
  rw [seen] at old
  change (restrictMem (scope base c.cpu) serial.mem).canExec (i.address base c.cpu) (byteLength i.bytes + 2) = true at old
  rw [restricted_exec held] at old
  refine ⟨?_, ⟨(c.placement i).window, ?_, (c.placement i).packed⟩⟩
  · intro j fits
    have code := ctx.loaded i j fits
    rw [seen] at code
    change UInt8.ofBitVec ((restrictMem (scope base c.cpu) serial.mem).read8
      (i.address base c.cpu + BitVec.ofNat 64 j)) = _ at code
    rw [restricted_read8] at code
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (same.memory _ (held j (by omega))).symm)).trans code
  · exact (canExec_cells_eq _ _ _ _ (fun j fit => same.memory _ (held j fit))).symm.trans old

theorem wrapper_actual {base : Addr} {c : Caller base} {s t serial actual : CPU}
    {events : List (List Access)} (path : Crypto.P256.ModAdd.RISCV64.Linked.Replay riscvInstructions base s events t)
    (ctx : Context (clip c) s) (env : c.Environment) (tick : Nat)
    (seen : s = view (scope base c.cpu) serial)
    (same : BorrowAgreement (scope base c.cpu).protected serial actual)
    {machine : Machine} (board : ScalarBoard machine) (state : StateAgrees machine actual) :
    ∃ final out physical, Crypto.P256.ModAdd.RISCV64.Linked.SailRun env.schedule tick machine actual events final out ∧
      Retirement c serial t events machine physical out final := by
  obtain ⟨physical, raw, aligned, frame⟩ := Crypto.BlsFp6Mul.RISCV64.restore_replay path serial seen
  have held (j : Nat) (fit : j < byteLength riscvInstructions + 2) :
      (scope base c.cpu).protected (base + BitVec.ofNat 64 j) := code_held (clip c) .wrapper j fit
  have borrowed := path.borrowed_accesses ctx.authority
  obtain ⟨out, scheduled, related⟩ := raw.scheduled env.schedule tick same
    (fun e he a ha => within_scope (borrowed e he a ha)) (fun j h => held j (by omega))
  obtain ⟨loaded, place⟩ := physical_code .wrapper ctx seen same
  have code : ScheduledCode env.schedule riscvInstructions base actual := by
    refine ⟨loaded, place, fun j fit => held j (by omega), ?_⟩
    intro atTick cpu exec
    exact (canExec_cells_eq _ _ _ _ (fun j fit => env.schedule.preserves atTick cpu _ (held j fit))).symm.trans exec
  obtain ⟨m, retired, final, stable⟩ := scheduled.to_sail wrapper_sail code env.ram borrowed board state
  exact ⟨m, out, physical, retired, ⟨.wrapper raw, aligned, frame, final, stable, related⟩⟩

theorem leaf_actual {base : Addr} {c : Caller base} {s t serial actual : CPU} {ops : List Op}
    {events : List (List Access)} (i : Image)
    (path : Crypto.Poly1305.RISCV64.Replay i.bytes (i.address base c.cpu) s ops events t)
    (ctx : Context (clip c) s) (env : c.Environment) (tick : Nat)
    (seen : s = view (scope base c.cpu) serial)
    (same : BorrowAgreement (scope base c.cpu).protected serial actual)
    (valid : (i.bytes.all fun bytes => (decodeChunk bytes).any validPoly) = true)
    (certificate : ∀ (m : Machine) n, DecodeProfile m → n < i.bytes.length →
      ChunkImageDecodeAt polyInstruction decodeChunk i.bytes m n)
    {machine : Machine} (board : ScalarBoard machine) (state : StateAgrees machine actual) :
    ∃ final out physical, PolySailRun env.schedule tick machine actual events final out ∧
      Retirement c serial t events machine physical out final := by
  obtain ⟨physical, raw, aligned, frame⟩ := Crypto.Kzg.Challenge.RISCV64.restore_replay path serial seen
  have held := code_held (clip c) i
  have authority := path.borrowed_accesses ctx.authority
  obtain ⟨out, scheduled, related⟩ := raw.scheduled env.schedule tick same
    (fun e he a ha => within_scope (authority e he a ha)) (fun j h => held j (by omega))
  obtain ⟨loaded, place⟩ := physical_code i ctx seen same
  have stays : ∀ tick cpu, cpu.mem.canExec (i.address base c.cpu) (byteLength i.bytes + 2) = true →
      (env.schedule.advance tick cpu).canExec (i.address base c.cpu) (byteLength i.bytes + 2) = true :=
    fun tick cpu exec => (canExec_cells_eq _ _ _ _ (fun j fit => env.schedule.preserves tick cpu _ (held j fit))).symm.trans exec
  have checked := scheduled.placement loaded place (fun j fit => held j (by omega)) stays
    (fun e he a ha kind => data_window_of_scope (authority e he a ha) env.ram kind)
  obtain ⟨m, retired, final, stable⟩ := scheduled.to_sail checked valid certificate board state
  exact ⟨m, out, physical, retired, ⟨.field i raw, aligned, frame, final, stable, related⟩⟩

end Crypto.BlsG2Compress.RISCV64
