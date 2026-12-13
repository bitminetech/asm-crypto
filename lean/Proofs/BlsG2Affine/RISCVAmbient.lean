import Proofs.BlsG2Affine.RISCVPaired
import Proofs.BlsFp6Mul.RISCVViewReplay
import Proofs.BlsG2Affine.Arithmetic
import Proofs.BlsFp2Inverse.RISCVEqual

namespace Crypto.BlsG2Affine.RISCV64.Ambient

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset allPerm_true_iff canExec_cells_eq read8_of_cell)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions within_scope)
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem restricted_scope restricted_read8 restricted_read64
  restricted_read restricted_write restricted_exec restore_replay)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpPow.RISCV64.Standard (Window)
open Crypto.BlsFp6Mul.RISCV64 (view_register view_mem)
open Crypto.BlsFp6Neg (readFp6)

set_option maxRecDepth 20000
set_option maxHeartbeats 7000000

structure Caller (base : Addr) where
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
  exponent : Window (Crypto.BlsFp2Inverse.RISCV64.exponentArea (inverseBase cpu))
  pool : Window (Crypto.BlsFp2Inverse.RISCV64.poolArea (inverseBase cpu))
  inverseAdd : Window (Crypto.BlsFp2Inverse.RISCV64.addArea (inverseBase cpu))
  inverseNegate : Window (Crypto.BlsFp2Inverse.RISCV64.negArea (inverseBase cpu))
  inverseAddMatch : readLimbs cpu.mem (Crypto.BlsFp2Inverse.RISCV64.addArea (inverseBase cpu)).base = modulusWords
  inverseNegateMatch : readLimbs cpu.mem (Crypto.BlsFp2Inverse.RISCV64.negArea (inverseBase cpu)).base = modulusWords
  one : Window (Crypto.BlsFp2Inverse.RISCV64.oneArea (inverseBase cpu))
  inputOutput : (inputArea cpu).Disjoint (outputArea cpu)
  inputStack : (inputArea cpu).Disjoint (frame cpu)
  outputStack : (outputArea cpu).Disjoint (frame cpu)
  separated : ∀ p, (scope cpu).exclusive p → ¬(scope cpu).shared p
  readInput : ∀ p, (inputArea cpu).Contains p → cpu.mem.canRead p 1 = true
  writeOutput : ∀ p, (outputArea cpu).Contains p → cpu.mem.canWrite p 1 = true
  readStack : ∀ p, (frame cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (frame cpu).Contains p → cpu.mem.canWrite p 1 = true
  readConstants : ∀ p, constants cpu p → cpu.mem.canRead p 1 = true
  multiplyPoolWindow : ∀ op, Window (multiplyPool cpu op)
  multiplyModulus : ∀ op, readLimbs cpu.mem (multiplyPool cpu op).base = modulusWords
  multiplyInverse : cpu.mem.read64 ((multiplyPool cpu .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  squarePoolWindow : ∀ op, Window (squarePool cpu op)
  squareModulus : ∀ op, readLimbs cpu.mem (squarePool cpu op).base = modulusWords
  squareInverse : cpu.mem.read64 ((squarePool cpu .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  exponentMatch : (readLimbs cpu.mem (Crypto.BlsFp2Inverse.RISCV64.exponentArea (inverseBase cpu)).base).value =
    EthLib.Cryptography.Bls.Fp.modulus - 2
  oneMatch : (readLimbs cpu.mem (Crypto.BlsFp2Inverse.RISCV64.oneArea (inverseBase cpu)).base).value =
    Crypto.BlsFpPow.montgomeryOne
  poolMatch : readLimbs cpu.mem (Crypto.BlsFp2Inverse.RISCV64.poolArea (inverseBase cpu)).base = modulusWords
  inverseMatch : cpu.mem.read64 ((Crypto.BlsFp2Inverse.RISCV64.poolArea (inverseBase cpu)).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  inputReduced : ∀ i : Fin 3, Crypto.BlsFp6Mul.reduced (read (layout cpu) cpu.mem (.input i))
  fetchSuffix : ∀ i, (fits : i < riscvReturnFetchSuffix.size) →
    cpu.mem.read8 (cpu.pc + BitVec.ofNat 64 (byteLength riscvInstructions + i)) =
      riscvReturnFetchSuffix[i].toBitVec

private theorem read_view (sc : BorrowScope) (m : Arm64.Memory) (p : Addr) :
    readLimbs (restrictMem sc m) p = readLimbs m p := by
  simp only [readLimbs, restricted_read64]

private theorem read_byte {sc : BorrowScope} {m : Arm64.Memory} {p : Addr}
    (held : sc.protected p) (grant : m.canRead p 1 = true) : (restrictMem sc m).canRead p 1 = true := by
  apply Eq.trans (restricted_read (p := p) (n := 1) ?_) grant
  intro i bound
  obtain rfl : i = 0 := by omega
  simpa using held

private theorem write_byte {sc : BorrowScope} {m : Arm64.Memory} {p : Addr}
    (held : sc.exclusive p) (grant : m.canWrite p 1 = true) : (restrictMem sc m).canWrite p 1 = true := by
  apply Eq.trans (restricted_write (p := p) (n := 1) ?_) grant
  intro i bound
  obtain rfl : i = 0 := by omega
  simpa using held

private noncomputable def clip {base : Addr} (c : Caller base) : Invocation base := by
  let sc := scope c.cpu
  have held (i : Image) (j : Nat) (fits : j < byteLength i.bytes + 2) :
      sc.protected (i.address c.cpu + BitVec.ofNat 64 j) :=
    .inl (.inl ⟨i, caller_region_contains_offset (i.region c.cpu) (c.placement i).window.noWrap j fits⟩)
  refine {
    cpu := view sc c.cpu
    pc := c.pc
    mapped := ?_
    placement := ?_
    returnAligned := c.returnAligned
    stackAligned := c.stackAligned
    stackAvailable := c.stackAvailable
    stackRAM := c.stackRAM
    input := c.input
    output := c.output
    exponent := c.exponent
    pool := c.pool
    inverseAdd := c.inverseAdd
    inverseNegate := c.inverseNegate
    inverseAddMatch := ?_
    inverseNegateMatch := ?_
    one := c.one
    inputOutput := c.inputOutput
    inputStack := c.inputStack
    outputStack := c.outputStack
    separated := c.separated
    readInput := fun p h => read_byte (.inl (.inr (.inr h))) (c.readInput p h)
    writeOutput := fun p h => write_byte (.inl h) (c.writeOutput p h)
    readStack := fun p h => read_byte (.inr (.inr h)) (c.readStack p h)
    writeStack := fun p h => write_byte (.inr h) (c.writeStack p h)
    readConstants := fun p h => read_byte (.inl (.inr (.inl h))) (c.readConstants p h)
    multiplyPoolWindow := c.multiplyPoolWindow
    multiplyModulus := ?_
    multiplyInverse := ?_
    squarePoolWindow := c.squarePoolWindow
    squareModulus := ?_
    squareInverse := ?_
    exponentMatch := ?_
    oneMatch := ?_
    poolMatch := ?_
    inverseMatch := ?_
    inputReduced := ?_
    ambient := sc
    ambientIncludes := fun _ h => h
    ambientConstantReadOnly := fun p h writes => c.separated p writes (.inr (.inl h))
    permissions := restricted_scope sc c.cpu.mem }
  · refine ⟨?_, fun i => (restricted_exec (held i)).trans (c.mapped.exec i), c.mapped.aligned⟩
    intro i j fits
    change UInt8.ofBitVec ((restrictMem sc c.cpu.mem).read8 (i.address c.cpu + BitVec.ofNat 64 j)) = _
    rw [restricted_read8]
    exact c.mapped.code i j fits
  · intro i
    exact ⟨(c.placement i).window, (restricted_exec (held i)).trans (c.placement i).executable,
      (c.placement i).packed⟩
  · exact (read_view _ _ _).trans c.inverseAddMatch
  · exact (read_view _ _ _).trans c.inverseNegateMatch
  · exact fun op => (read_view _ _ _).trans (c.multiplyModulus op)
  · exact (restricted_read64 _ _ _).trans c.multiplyInverse
  · exact fun op => (read_view _ _ _).trans (c.squareModulus op)
  · exact (restricted_read64 _ _ _).trans c.squareInverse
  · change (readLimbs (restrictMem sc c.cpu.mem) _).value = _
    rw [read_view]
    exact c.exponentMatch
  · change (readLimbs (restrictMem sc c.cpu.mem) _).value = _
    rw [read_view]
    exact c.oneMatch
  · change readLimbs (restrictMem sc c.cpu.mem) _ = _
    rw [read_view]
    exact c.poolMatch
  · change (restrictMem sc c.cpu.mem).read64 _ = _
    rw [restricted_read64]
    exact c.inverseMatch
  · intro i
    unfold read
    simp only [view_mem, read_view]
    exact c.inputReduced i

structure Environment {base : Addr} (c : Caller base) where
  schedule : MemorySchedule (scope c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (scope c.cpu) (event tick state)
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu
  ram : ∀ p, (scope c.cpu).protected p → RAMWindow p 1

def SailExecution {base : Addr} {c : Caller base} (env : Environment c)
    (events : List (List Access)) (out : CPU) : Prop :=
  ∃ final, SailPath env.schedule (inverseBase c.cpu) 0 env.machine c.cpu events final out ∧
    StateAgrees final out ∧ SystemRegistersAgree env.machine final

structure Result {base : Addr} (c : Caller base) (out : CPU) : Prop where
  value : outputValue c.cpu out = reference (inputPoint c.cpu)
  canonical : Crypto.BlsFp6Mul.reduced (outputValue c.cpu out).1 ∧
    Crypto.BlsFp6Mul.reduced (outputValue c.cpu out).2
  decoded : (Crypto.BlsFp6Mul.toFp2 (outputValue c.cpu out).1,
    Crypto.BlsFp6Mul.toFp2 (outputValue c.cpu out).2) = (decode (inputPoint c.cpu)).toAffine
  status : out.reg 10#5 = 0#64
  returns : out.pc = c.cpu.reg 1#5
  stack : out.reg 2#5 = c.cpu.reg 2#5
  link : out.reg 1#5 = c.cpu.reg 1#5
  regs : Kept c.cpu out
  frame : ∀ p, (scope c.cpu).protected p → ¬(frame c.cpu).Contains p →
    ¬(outputArea c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p

theorem output_agreement {base : Addr} (c : Invocation base) {s t : CPU}
    (same : BorrowAgreement c.ambient.protected s t) :
    outputValue c.cpu s = outputValue c.cpu t := by
  have part (i : Fin 2) :
      read (layout c.cpu) s.mem (.output i) = read (layout c.cpu) t.mem (.output i) := by
    apply read_agree (valid_layout c)
    intro p hit
    apply same.memory p ∘ c.ambientIncludes p ∘ Or.inr ∘ Or.inl
    exact Operand.inside (valid_layout c) hit
  unfold outputValue
  exact congrArg₂ Prod.mk (part 0) (part 1)

private theorem input_view (c : CPU) (sc : BorrowScope) :
    inputPoint (view sc c) = inputPoint c := by
  unfold inputPoint inputValue readFp6 Crypto.BlsFp6Neg.gatherFp6 Crypto.BlsFp6Neg.readFp2 Crypto.BlsFpNeg.ARM64.readWords
  simp only [view_mem, layout, frame, view_register, restricted_read64]

open Crypto.P256.ModAdd.RISCV64.Linked (Replay Loaded CheckedSailImage SailRun)
open Crypto.BlsFpInverse.RISCV64.Standard (EnclosingFull restore_enclosing widen_placement)

private theorem segment_full {sc : BorrowScope} {s t raw current : CPU} {bytes : List (Array UInt8)}
    {address : Addr} {events : List (List Access)} (run : Replay bytes address s events t)
    (checked : CheckedSailImage bytes) (loaded : Loaded bytes address s.mem)
    (placement : ChunkCodePlacement bytes address s.mem)
    (rights : ∀ e ∈ events, ∀ a ∈ e, CallAccess sc (memoryEvent a))
    (held : ∀ i < byteLength bytes + 2, sc.protected (address + BitVec.ofNat 64 i))
    (small : s = view sc raw) (env : MemorySchedule sc.protected) (tick : Nat)
    (agree : BorrowAgreement sc.protected raw current) (ram : ∀ p, sc.protected p → RAMWindow p 1)
    {machine : Machine} (board : ScalarBoard machine) (state : StateAgrees machine current) :
    ∃ serial final out, Replay bytes address raw events serial ∧ t = view sc serial ∧
      (∀ p, ¬sc.exclusive p → serial.mem.cells p = raw.mem.cells p) ∧
      SailRun env tick machine current events final out ∧ StateAgrees final out ∧
      SystemRegistersAgree machine final ∧ BorrowAgreement sc.protected serial out := by
  obtain ⟨serial, replay, seen, frame⟩ := restore_replay run raw small
  obtain ⟨out, schedule, related⟩ := replay.scheduled env tick agree
    (fun e he a ha => within_scope (rights e he a ha)) (fun j h => held j (by omega))
  have placed : ChunkCodePlacement bytes address raw.mem := by
    apply widen_placement (sc := sc)
    change ChunkCodePlacement bytes address (view sc raw).mem
    rw [← small]
    exact placement
  have code : ScheduledCode env bytes address current := by
    refine ⟨?_, ⟨placed.window, ?_, placed.packed⟩, (fun j fits => held j (by omega)), ?_⟩
    · intro j fits
      have same := agree.memory _ (held j (by omega))
      have h := loaded j fits
      change UInt8.ofBitVec (s.mem.read8 _) = _ at h
      rw [small, view_mem, restricted_read8] at h
      exact (congrArg UInt8.ofBitVec (read8_of_cell _ same.symm)).trans h
    · have same (j : Nat) (fits : j < byteLength bytes + 2) := agree.memory _ (held j fits)
      exact (canExec_cells_eq _ _ _ _ same).symm.trans placed.executable
    · intro pos cpu exec
      have same (j : Nat) (fits : j < byteLength bytes + 2) := env.preserves pos cpu _ (held j fits)
      exact (canExec_cells_eq _ _ _ _ same).symm.trans exec
  obtain ⟨final, sail, stateOut, system⟩ := schedule.to_sail checked code ram rights board state
  exact ⟨serial, final, out, replay, seen, frame, sail, stateOut, system, related⟩

private theorem quadratic_full {base : Addr} {c : Crypto.BlsFp2Inverse.RISCV64.Invocation base}
    {s t : CPU} {events : List (List Access)}
    (native : Crypto.BlsFp2Inverse.RISCV64.Native c s events t)
    (env : MemorySchedule c.ambient.protected) (tick : Nat)
    (ram : ∀ p, c.ambient.protected p → RAMWindow p 1)
    {raw current : CPU} {machine : Machine}
    (small : s = view c.ambient raw) (agree : BorrowAgreement c.ambient.protected raw current)
    (board : ScalarBoard machine) (state : StateAgrees machine current) :
    ∃ serial final out, Crypto.BlsFp2Inverse.RISCV64.FullPath base raw events serial ∧ t = view c.ambient serial ∧
      (∀ p, ¬c.ambient.exclusive p → serial.mem.cells p = raw.mem.cells p) ∧
      Crypto.BlsFp2Inverse.RISCV64.SailPath env base tick machine current events final out ∧
      StateAgrees final out ∧ SystemRegistersAgree machine final ∧ BorrowAgreement c.ambient.protected serial out := by
  induction native generalizing tick raw current machine with
  | empty =>
    exact ⟨raw, machine, current, .empty _, small, fun _ _ => rfl,
      .empty _ _ _, state, fun _ _ => rfl, agree⟩
  | @segment i _ _ _ ctx checked run =>
    have rights := run.borrowed_accesses (c.permissions.preserved ctx.permissions)
    have held (j : Nat) (fits : j < byteLength (Crypto.BlsFp2Inverse.RISCV64.codeBytes i) + 2) :
        c.ambient.protected (Crypto.BlsFp2Inverse.RISCV64.codeBase base i + BitVec.ofNat 64 j) := by
      apply c.ambientIncludes
      exact .inl (.inl ⟨i, caller_region_contains_offset (Crypto.BlsFp2Inverse.RISCV64.codeArea base i)
        (c.placement i).window.noWrap j fits⟩)
    obtain ⟨serial, final, out, replay, seen, frame, sail, board, system, related⟩ :=
      segment_full run checked (ctx.mapped.encoded i)
        ⟨(c.placement i).window, ctx.mapped.executable i, checked.packed⟩
        rights held small env tick agree ram board state
    exact ⟨serial, final, out, .segment replay, seen, frame, .segment sail, board, system, related⟩
  | inverse ctx here run =>
    obtain ⟨serial, final, out, replay, seen, frame, sail, board, system, related⟩ :=
      restore_enclosing (fun p h => c.ambientIncludes p (Crypto.BlsFp2Inverse.RISCV64.inverse_held here p h))
        (c.permissions.preserved ctx.permissions) run small tick agree ram board state
    exact ⟨serial, final, out, .inverse replay, seen, frame, .inverse sail, board, system, related⟩
  | @append _ _ _ head tail _ _ first last =>
    obtain ⟨mid, m, running, front, seen, frameA, sailA, stateA, systemA, relA⟩ := first tick small agree board state
    obtain ⟨serial, final, out, back, eq, frameB, sailB, stateB, systemB, relB⟩ :=
      last (tick + head.length) seen relA (board.of_system systemA) stateA
    exact ⟨serial, final, out, .append front back, eq, fun p h => (frameB p h).trans (frameA p h),
      .append sailA sailB, stateB, systemA.trans systemB, relB⟩

inductive FullPath (start : CPU) : CPU → List (List Access) → CPU → Prop where
  | nil (s : CPU) : FullPath start s [] s
  | segment {i : Image} {s t : CPU} {events : List (List Access)}
      (path : Replay i.bytes (i.address start) s events t) : FullPath start s events t
  | inverse {s t : CPU} {events : List (List Access)}
      (path : Crypto.BlsFp2Inverse.RISCV64.FullPath (inverseBase start) s events t) : FullPath start s events t
  | append {s mid t : CPU} {head tail : List (List Access)}
      (first : FullPath start s head mid) (last : FullPath start mid tail t) :
      FullPath start s (head ++ tail) t

private theorem scheduled_full {base : Addr} {c : Invocation base} {s t : CPU} {events : List (List Access)}
    (native : Native c s events t) (env : MemorySchedule c.ambient.protected) (tick : Nat)
    (ram : ∀ p, c.ambient.protected p → RAMWindow p 1)
    {raw current : CPU} {machine : Machine}
    (small : s = view c.ambient raw) (agree : BorrowAgreement c.ambient.protected raw current)
    (board : ScalarBoard machine) (state : StateAgrees machine current) :
    ∃ serial final out, FullPath c.cpu raw events serial ∧ t = view c.ambient serial ∧
      (∀ p, ¬c.ambient.exclusive p → serial.mem.cells p = raw.mem.cells p) ∧
      SailPath env (inverseBase c.cpu) tick machine current events final out ∧ StateAgrees final out ∧
      SystemRegistersAgree machine final ∧ BorrowAgreement c.ambient.protected serial out := by
  induction native generalizing tick raw current machine with
  | nil =>
    exact ⟨raw, machine, current, .nil _, small, fun _ _ => rfl, .nil _ _ _, state, fun _ _ => rfl, agree⟩
  | @segment i _ _ _ ctx ordinary run =>
    have checked := i.verified ordinary
    obtain ⟨serial, final, out, replay, seen, frame, sail, board, system, related⟩ :=
      segment_full run checked (ctx.mapped.code i) ⟨(c.placement i).window, ctx.mapped.exec i, checked.packed⟩
        (run.borrowed_accesses (c.permissions.preserved ctx.permissions)) (image_held c i)
        small env tick agree ram board state
    exact ⟨serial, final, out, .segment replay, seen, frame, .segment sail, board, system, related⟩
  | inverse entry ctx even canonical run =>
    obtain ⟨serial, final, out, replay, seen, frame, sail, board, system, related⟩ :=
      quadratic_full run env tick ram small agree board state
    exact ⟨serial, final, out, .inverse replay, seen, frame, .inverse sail, board, system, related⟩
  | @append _ _ _ head tail _ _ first last =>
    obtain ⟨mid, m, running, front, seen, frameA, sailA, stateA, systemA, relA⟩ := first tick small agree board state
    obtain ⟨serial, final, out, back, eq, frameB, sailB, stateB, systemB, relB⟩ :=
      last (tick + head.length) seen relA (board.of_system systemA) stateA
    exact ⟨serial, final, out, .append front back, eq, fun p h => (frameB p h).trans (frameA p h),
      .append sailA sailB, stateB, systemA.trans systemB, relB⟩

private theorem unclipped_path {base : Addr} {c : Caller base} {s t : CPU} {events : List (List Access)}
    (path : FullPath (clip c).cpu s events t) : FullPath c.cpu s events t := by
  induction path with
  | nil => exact .nil _
  | @segment i _ _ _ run =>
    have address : i.address (clip c).cpu = i.address c.cpu := by cases i <;> rfl
    exact .segment (i := i) (address ▸ run)
  | inverse run => exact .inverse run
  | append _ _ h₁ h₂ => exact .append h₁ h₂

def Scheduled {base : Addr} (c : Caller base) (env : Environment c)
    (events : List (List Access)) (out : CPU) : Prop :=
  SailExecution env events out ∧
    ∃ serial, FullPath c.cpu c.cpu events serial ∧
      ∀ p, ¬(scope c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p

theorem realize {base : Addr} (c : Caller base) (env : Environment c)
    {out : CPU} {events : List (List Access)} (path : Native (clip c) (clip c).cpu events out)
    (result : SerialResult (clip c) out) :
    ∃ actual, Scheduled c env events actual ∧ Result c actual ∧
      ∀ e ∈ events, ∀ a ∈ e.map memoryEvent, CallAccess (scope c.cpu) a := by
  obtain ⟨serial, final, actual, full, seen, frameData, execution, physical, system, agrees⟩ :=
    scheduled_full path env.schedule 0 env.ram rfl (BorrowAgreement.refl _ _) env.board env.initial
  have reg (r : Reg) : actual.reg r = out.reg r := by
    rw [seen, view_register]
    simp only [CPU.reg, agrees.registers]
  have pc : actual.pc = out.pc := by rw [seen]; exact agrees.pc.symm
  have pulled : outputValue (clip c).cpu out = outputValue c.cpu serial := by
    rw [seen]
    simp only [outputValue, read, show (clip c).cpu = view (scope c.cpu) c.cpu from rfl,
      layout, frame, view_register, view_mem, read_view]
  have value := (output_agreement (clip c) agrees).symm.trans (pulled.symm.trans result.value)
  rw [show (clip c).cpu = view (scope c.cpu) c.cpu from rfl, input_view] at value
  exact ⟨actual, ⟨⟨final, execution, physical, system⟩, serial, unclipped_path full, frameData⟩,
    ⟨value, value.symm ▸ reference_canonical _, value.symm ▸ reference_decoded _, (reg _).trans result.status,
    pc.trans result.returns, (reg _).trans result.stack, (reg _).trans result.link,
    fun r kept => (reg r).trans (result.regs r kept),
    fun p held stack output => (agrees.memory p held).symm.trans (frameData p (fun h => h.elim output stack))⟩,
    fun e hit a present => by
      obtain ⟨original, member, rfl⟩ := List.mem_map.mp present
      exact path.borrowed e hit original member⟩

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Caller
  Environment := Environment
  Profile := fun _ => List Access → Nat
  scope := fun {_} c => scope c.cpu
  accesses := List.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick s := env.permitted tick s
  result := Result
  stepBound := fun _ => instructionBound
  scheduled := Scheduled
  costed := fun c env profile events out cost => Scheduled c env events out ∧ cost = (events.map profile).sum
  samePublic := fun c d => Public c.cpu d.cpu

namespace bls_g2_affine

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) ?_
  · intro base c env
    obtain ⟨_, _, events, bound, path, _, facts, _⟩ := paired (clip c) (clip c) ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨out, scheduled, result, permitted⟩ := realize c env path facts
    exact ⟨out, events, scheduled, bound, result, permitted⟩
  · intro base c d envC envD same profile
    obtain ⟨_, _, events, _, head, tail, valueC, valueD⟩ := paired (clip c) (clip d) ⟨same.input, same.output, same.stack, same.link⟩
    obtain ⟨outC, runC, _, _⟩ := realize c envC head valueC
    obtain ⟨outD, runD, _, _⟩ := realize d envD tail valueD
    exact ⟨outC, outD, events, (events.map profile).sum, ⟨runC, rfl⟩, ⟨runD, rfl⟩⟩
  · intro base c env profile events out cost proof
    exact proof.1

#print axioms equal

end bls_g2_affine
end Crypto.BlsG2Affine.RISCV64.Ambient
