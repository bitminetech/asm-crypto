import Proofs.BlsFp12Inverse.RISCVFullPath

set_option maxRecDepth 16000
set_option maxHeartbeats 3500000

namespace Crypto.BlsFp12Inverse.RISCV64.Ambient

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort (RAMWindow ChunkCodePlacement)
open Crypto.BlsFpPow.RISCV64.Standard (Window)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion stackRegion_valid stackRegion_slice)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay)

open Crypto.RISCV64 (Addr CPU Reg Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256 (BorrowedNative)

open Crypto.BlsFp6Mul.RISCV64
  (view view_mem restrictMem restricted_read8 restricted_read64 restricted_scope
    restricted_read restricted_write restricted_exec)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.Keccak256 (byteLength)

private theorem clip_read {borrow : BorrowScope} {m : Arm64.Memory} {p : Addr}
    (inside : borrow.protected p) (allow : m.canRead p 1 = true) :
    (restrictMem borrow m).canRead p 1 = true := by
  refine (restricted_read (n := 1) ?_).trans allow
  intro i hi
  have zero : i = 0 := by omega
  simpa [zero] using inside

private theorem clip_write {borrow : BorrowScope} {m : Arm64.Memory} {p : Addr}
    (inside : borrow.exclusive p) (allow : m.canWrite p 1 = true) :
    (restrictMem borrow m).canWrite p 1 = true := by
  refine (restricted_write (n := 1) ?_).trans allow
  intro i hi
  have zero : i = 0 := by omega
  simpa [zero] using inside

theorem readLimbs_view (sc : BorrowScope) (s : CPU) (p : Addr) :
    readLimbs (view sc s).mem p = readLimbs s.mem p := by
  simp only [view_mem, readLimbs, restricted_read64]

open Crypto.BlsFp6Mul.RISCV64 (view_regs view_pc)

structure Call (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  mapped : Mapped cpu cpu
  placement : ∀ i : Image, ChunkCodePlacement i.bytes (i.address cpu) cpu.mem
  returnAligned : (cpu.reg 1).toNat % 2 = 0
  stackAligned : (cpu.reg 2).toNat % 16 = 0
  stackAvailable : stackBytes ≤ (cpu.reg 2).toNat
  stackRAM : RAMWindow (frame cpu).base stackBytes
  input : Window (inputArea cpu)
  output : Window (outputArea cpu)
  exponent : Window (Crypto.BlsFp2Inverse.RISCV64.exponentArea (BlsFp6Inverse.RISCV64.inverseBase (nested cpu)))
  pool : Window (Crypto.BlsFp2Inverse.RISCV64.poolArea (BlsFp6Inverse.RISCV64.inverseBase (nested cpu)))
  addPool : Window (Crypto.BlsFp2Inverse.RISCV64.addArea (BlsFp6Inverse.RISCV64.inverseBase (nested cpu)))
  negPool : Window (Crypto.BlsFp2Inverse.RISCV64.negArea (BlsFp6Inverse.RISCV64.inverseBase (nested cpu)))
  one : Window (Crypto.BlsFp2Inverse.RISCV64.oneArea (BlsFp6Inverse.RISCV64.inverseBase (nested cpu)))
  arithmetic : ∀ inv op, Window (arithmeticPool cpu inv op)
  arithmeticMatch : ∀ inv op, readLimbs cpu.mem (arithmeticPool cpu inv op).base = modulusWords
  arithmeticInverse : ∀ inv, cpu.mem.read64 ((arithmeticPool cpu inv .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  localWindow : ∀ op, Window (localPool cpu op)
  localMatch : ∀ op, readLimbs cpu.mem (localPool cpu op).base = modulusWords
  inputOutput : (inputArea cpu).Disjoint (outputArea cpu)
  inputStack : (inputArea cpu).Disjoint (frame cpu)
  outputStack : (outputArea cpu).Disjoint (frame cpu)
  separated : ∀ p, (scope cpu).exclusive p → ¬(scope cpu).shared p
  readInput : ∀ p, (inputArea cpu).Contains p → cpu.mem.canRead p 1 = true
  readOutput : ∀ p, (outputArea cpu).Contains p → cpu.mem.canRead p 1 = true
  writeOutput : ∀ p, (outputArea cpu).Contains p → cpu.mem.canWrite p 1 = true
  readStack : ∀ p, (frame cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (frame cpu).Contains p → cpu.mem.canWrite p 1 = true
  readConstants : ∀ p, constants cpu p → cpu.mem.canRead p 1 = true
  exponentMatch : (readLimbs cpu.mem (Crypto.BlsFp2Inverse.RISCV64.exponentArea (BlsFp6Inverse.RISCV64.inverseBase (nested cpu))).base).value =
    EthLib.Cryptography.Bls.Fp.modulus - 2
  oneMatch : (readLimbs cpu.mem (Crypto.BlsFp2Inverse.RISCV64.oneArea (BlsFp6Inverse.RISCV64.inverseBase (nested cpu))).base).value =
    Crypto.BlsFpPow.montgomeryOne
  addMatch : readLimbs cpu.mem (Crypto.BlsFp2Inverse.RISCV64.addArea (BlsFp6Inverse.RISCV64.inverseBase (nested cpu))).base = modulusWords
  negMatch : readLimbs cpu.mem (Crypto.BlsFp2Inverse.RISCV64.negArea (BlsFp6Inverse.RISCV64.inverseBase (nested cpu))).base = modulusWords
  poolMatch : readLimbs cpu.mem (Crypto.BlsFp2Inverse.RISCV64.poolArea (BlsFp6Inverse.RISCV64.inverseBase (nested cpu))).base = modulusWords
  inverseMatch : cpu.mem.read64 ((Crypto.BlsFp2Inverse.RISCV64.poolArea (BlsFp6Inverse.RISCV64.inverseBase (nested cpu))).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  inputCanonical : ∀ i : Fin 2, (coefficients (layout cpu) cpu.mem .input i).canonical

private theorem image_in_scope {base : Addr} (c : Call base) (i : Image) (off : Nat)
    (fits : off < byteLength i.bytes + 2) :
    (scope c.cpu).protected (i.address c.cpu + BitVec.ofNat 64 off) :=
  .inl (.inl ⟨i, caller_region_contains_offset (i.region c.cpu) (c.placement i).window.noWrap off fits⟩)

private noncomputable def clipped {base : Addr} (c : Call base) : Invocation base :=
  { c with
    cpu := view (scope c.cpu) c.cpu
    mapped := {
      code := fun i j h => by
        change UInt8.ofBitVec ((view (scope c.cpu) c.cpu).mem.read8
          (i.address c.cpu + BitVec.ofNat 64 j)) = _
        simpa only [view_mem, restricted_read8] using c.mapped.code i j h
      exec := fun i => (restricted_exec (m := c.cpu.mem) (image_in_scope c i)).trans (c.mapped.exec i)
      aligned := c.mapped.aligned
      suffix := fun rotate j fits => by
        change (view (scope c.cpu) c.cpu).mem.read8 ((fetchImage rotate).address c.cpu +
          BitVec.ofNat 64 (byteLength (fetchImage rotate).bytes + j)) = _
        rw [view_mem,restricted_read8]
        exact c.mapped.suffix rotate j fits }
    placement := fun i =>
      ⟨(c.placement i).window,
        (restricted_exec (m := c.cpu.mem) (image_in_scope c i)).trans (c.placement i).executable,
        (c.placement i).packed⟩
    readInput := fun p h => clip_read (.inl (.inr (.inr h))) (c.readInput p h)
    readOutput := fun p h => clip_read (.inr (.inl h)) (c.readOutput p h)
    writeOutput := fun p h => clip_write (.inl h) (c.writeOutput p h)
    readStack := fun p h => clip_read (.inr (.inr h)) (c.readStack p h)
    writeStack := fun p h => clip_write (.inr h) (c.writeStack p h)
    readConstants := fun p h => clip_read (.inl (.inr (.inl h))) (c.readConstants p h)
    exponentMatch := by simpa only [readLimbs_view] using c.exponentMatch
    oneMatch := by simpa only [readLimbs_view] using c.oneMatch
    poolMatch := by simpa only [readLimbs_view] using c.poolMatch
    addMatch := by simpa only [readLimbs_view] using c.addMatch
    negMatch := by simpa only [readLimbs_view] using c.negMatch
    inverseMatch := by simpa only [view_mem, restricted_read64] using c.inverseMatch
    arithmeticMatch := by simpa only [readLimbs_view] using c.arithmeticMatch
    arithmeticInverse := by simpa only [view_mem, restricted_read64] using c.arithmeticInverse
    localMatch := by simpa only [readLimbs_view] using c.localMatch
    inputCanonical := by
      intro i
      change (coefficients (layout c.cpu) (view (scope c.cpu) c.cpu).mem .input i).canonical
      simpa only [coefficients, Crypto.BlsFp6Neg.readFp6, Crypto.BlsFp6Neg.readFp2,
        Crypto.BlsFpNeg.ARM64.readWords, view_mem, restricted_read64] using c.inputCanonical i
    ambient := scope c.cpu
    ambientIncludes := fun _ h => h
    ambientConstantReadOnly := fun p h w => c.separated p w (.inr (.inl h))
    permissions := restricted_scope _ _ }

structure Call.Environment {base : Addr} (c : Call base) where
  schedule : MemorySchedule (scope c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (scope c.cpu) (event tick state)
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu
  ram : ∀ p, (scope c.cpu).protected p → RAMWindow p 1

def SailExecution {base : Addr} {c : Call base} (env : c.Environment)
    (events : List (List Access)) (out : CPU) : Prop :=
  ∃ final, SailPath env.schedule (BlsFp6Inverse.RISCV64.inverseBase (nested c.cpu)) 0 env.machine c.cpu events final out ∧
    StateAgrees final out ∧ SystemRegistersAgree env.machine final

structure Result {base : Addr} (c : Call base) (out : CPU) : Prop where
  value : outputValue c.cpu out = reference (inputValue c.cpu)
  status : out.reg 10#5 = 0#64
  returns : out.pc = c.cpu.reg 1#5
  stack : out.reg 2#5 = c.cpu.reg 2#5
  link : out.reg 1#5 = c.cpu.reg 1#5
  regs : Kept c.cpu out
  frame : ∀ p, (scope c.cpu).protected p → ¬(frame c.cpu).Contains p →
    ¬(outputArea c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p

def Executed {base : Addr} (c : Call base) (env : c.Environment)
    (events : List (List Access)) (out : CPU) : Prop :=
  SailExecution env events out ∧
    ∃ serial, FullPath c.cpu c.cpu events serial ∧
      ∀ p, ¬(scope c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p

private theorem input_view (sc : BorrowScope) (s : CPU) : inputValue (view sc s) = inputValue s := by
  change Crypto.BlsFp12Mul.element (view sc s).mem ((layout s).base .input) = _
  simp only [inputValue, Crypto.BlsFp12Mul.element, Crypto.BlsFp6Neg.readFp6, Crypto.BlsFp6Neg.readFp2,
    Crypto.BlsFpNeg.ARM64.readWords, view_mem, restricted_read64]

private theorem output_view (sc : BorrowScope) (s t : CPU) :
    outputValue (view sc s) (view sc t) = outputValue s t := by
  change Crypto.BlsFp12Mul.values (view sc t).mem ((layout s).base .result) = _
  simp only [outputValue, Crypto.BlsFp12Mul.values, Crypto.BlsFp6Neg.readFp6, Crypto.BlsFp6Neg.readFp2,
    Crypto.BlsFpNeg.ARM64.readWords, view_mem, restricted_read64]

private theorem rebase {base : Addr} (c : Call base) {s t : CPU} {events : List (List Access)}
    (path : FullPath (clipped c).cpu s events t) : FullPath c.cpu s events t := by
  induction path with
  | nil => exact .nil _
  | @segment i _ _ _ run =>
    have addr : i.address (clipped c).cpu = i.address c.cpu := by
      cases i with
      | wrapper => rfl
      | multiply i => exact multiply_image (s := anchor (clipped c).cpu riscvMulDelta) (origin := c.cpu) rfl i
      | subtract i => exact subtract_image (s := anchor (clipped c).cpu riscvSubDelta) (origin := c.cpu) rfl i
      | negate i => exact negate_image (s := anchor (clipped c).cpu riscvNegDelta) (origin := c.cpu) rfl i
      | rotate i => cases i with
        | wrapper => rfl
        | child j => cases j <;> rfl
      | inverse i =>
        cases i with
        | wrapper | inverse => rfl
        | add j | subtract j | nonresidue j | multiply j | square j => cases j <;> rfl
    exact .segment (addr ▸ run)
  | inverse run => exact .inverse (rebase_inverse (a := nested (clipped c).cpu) rfl run)
  | append _ _ first last => exact .append first last

theorem realize {base : Addr} (c : Call base) (env : c.Environment) {out : CPU}
    {events : List (List Access)}
    (path : Native (clipped c) (clipped c).cpu events out) (result : SerialResult (clipped c) out) :
    ∃ actual, Executed c env events actual ∧ Result c actual ∧
      ∀ e ∈ events, ∀ a ∈ e.map memoryEvent, CallAccess (scope c.cpu) a := by
  obtain ⟨serial, final, actual, whole, seen, unchanged, execution, physical, system, agrees⟩ :=
    scheduled_full path env.schedule env.ram 0 rfl env.board env.initial (BorrowAgreement.refl _ _)
  have reg (r : Reg) : actual.reg r = out.reg r := by rw [seen]; simp only [CPU.reg, agrees.registers, view_regs]
  have value : outputValue c.cpu serial = reference (inputValue c.cpu) := by
    have small := result.value
    rw [seen] at small
    change outputValue (view (scope c.cpu) c.cpu) (view (scope c.cpu) serial) =
      reference (inputValue (view (scope c.cpu) c.cpu)) at small
    rwa [output_view, input_view] at small
  have same : outputValue c.cpu serial = outputValue c.cpu actual := output_agreement (clipped c) agrees
  refine ⟨actual, ⟨⟨final, execution, physical, system⟩, serial, rebase c whole, unchanged⟩,
    ⟨same.symm.trans value, (reg _).trans result.status,
      agrees.pc.symm.trans ?_, (reg _).trans result.stack, (reg _).trans result.link,
      fun r present => (reg r).trans (result.regs r present),
      fun p held stack output => (agrees.memory p held).symm.trans (unchanged p (fun h => h.elim output stack))⟩, ?_⟩
  · have ret := result.returns
    simpa only [seen, view_pc] using ret
  · intro e hit a present
    obtain ⟨original, member, rfl⟩ := List.mem_map.mp present
    exact path.borrowed e hit original member

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => Unit
  scope := fun {_} c => scope c.cpu
  accesses := List.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick s := env.permitted tick s
  result := Result
  stepBound := fun _ => instructionBound
  scheduled := fun c env events out => Executed c env events out
  costed := fun c env _ events out cost => Executed c env events out ∧ cost = events.length
  samePublic := fun c d => Public c.cpu d.cpu

namespace bls_fp12_inverse

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨_, _, events, bound, path, _, facts, _⟩ := paired (clipped c) (clipped c) ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨out, scheduled, result, permitted⟩ := realize c env path facts
    exact ⟨out, events, scheduled, bound, result, permitted⟩
  · intro base c d envC envD same _
    obtain ⟨_, _, events, _, head, tail, valueC, valueD⟩ := paired (clipped c) (clipped d) ⟨same.input, same.output, same.stack, same.link⟩
    obtain ⟨outC, runC, _, _⟩ := realize c envC head valueC
    obtain ⟨outD, runD, _, _⟩ := realize d envD tail valueD
    exact ⟨outC, outD, events, events.length, ⟨runC, rfl⟩, ⟨runD, rfl⟩⟩
  · intro base c env profile events out cost proof
    exact proof.1

#print axioms equal

end bls_fp12_inverse
end Crypto.BlsFp12Inverse.RISCV64.Ambient
