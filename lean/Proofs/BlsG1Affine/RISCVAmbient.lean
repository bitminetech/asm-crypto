import Proofs.BlsG1Affine.RISCVEqual
import Proofs.BlsFp6Mul.RISCVViewReplay
import Proofs.BlsFpSqrt.RISCVStandardPowerView

namespace Crypto.BlsG1Affine.RISCV64.Ambient

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset allPerm_true_iff canExec_cells_eq read8_of_cell)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions within_scope)
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem restricted_scope restricted_read8 restricted_read64
  restricted_read restricted_write restricted_exec restore_replay)
open Crypto.BlsFpSqrt.RISCV64.Standard (restore_poly restore_power)
open Crypto.BlsFpMul.RISCV64 (readLimbs)

set_option maxRecDepth 20000
set_option maxHeartbeats 7000000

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
    change (readLimbs (restrictMem sc c.cpu.mem) _).value < _
    rw [read_view]
    exact c.inputReduced i

structure Environment {base : Addr} (c : Caller base) where
  schedule : MemorySchedule (scope c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (scope c.cpu) (event tick state)
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu
  ram : ∀ p, (scope c.cpu).protected p → RAMWindow p 1

open Crypto.BlsFpInverse.RISCV64.Standard
  (callEvents preludeImage entry linkStep powAt tailImage finish)
open Crypto.Poly1305.RISCV64
open Crypto.P256.ModAdd.RISCV64.Linked in
inductive FullPath (start : CPU) : CPU → List (List Access) → CPU → Prop where
  | nil (s : CPU) : FullPath start s [] s
  | segment {s t events}
      (run : Replay Image.wrapper.bytes start.pc s events t) : FullPath start s events t
  | multiply {s t events}
      (pc : s.pc = multiplyBase start)
      (run : Crypto.Poly1305.RISCV64.Replay Crypto.BlsFpMul.Standard.riscvInstructions s.pc s
        Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode events t) : FullPath start s events t
  | inverse {s prologue powered out front middle back}
      (pc : s.pc = inverseBase start)
      (before : Crypto.Poly1305.RISCV64.Replay preludeImage s.pc s entry front prologue)
      (power : Crypto.BlsFpPow.RISCV64.Standard.Native (powAt s.pc) (linkStep prologue) middle powered)
      (after : Crypto.Poly1305.RISCV64.Replay tailImage powered.pc powered Crypto.BlsFpInverse.RISCV64.Standard.finish back out) :
      FullPath start s (front ++ (callEvents s.pc ++ (middle ++ back))) out
  | append {s mid t head rest} (first : FullPath start s head mid) (last : FullPath start mid rest t) :
      FullPath start s (head ++ rest) t

private theorem raw_loaded {sc : BorrowScope} {m : Arm64.Memory} {p : Addr}
    {bytes : List (Array UInt8)}
    (code : Crypto.P256.ModAdd.RISCV64.Linked.Loaded bytes p (restrictMem sc m)) :
    Crypto.P256.ModAdd.RISCV64.Linked.Loaded bytes p m := by
  intro j fits
  have h := code j fits
  change UInt8.ofBitVec ((restrictMem sc m).read8 (p + BitVec.ofNat 64 j)) = _ at h
  rw [restricted_read8] at h
  exact h

private theorem raw_placement {sc : BorrowScope} {m : Arm64.Memory} {p : Addr}
    {bytes : List (Array UInt8)} (code : ChunkCodePlacement bytes p (restrictMem sc m)) :
    ChunkCodePlacement bytes p m := by
  have held (j : Nat) (fits : j < byteLength bytes + 2) : sc.protected (p + BitVec.ofNat 64 j) :=
    (restricted_scope sc m).exec _ ((allPerm_true_iff _ _ _ _).mp code.executable j fits)
  exact ⟨code.window, (restricted_exec held).symm.trans code.executable, code.packed⟩

private theorem raw_window {sc : BorrowScope} {bytes : List (Array UInt8)} {s actual : CPU}
    (seen : s = view sc actual) (placed : ChunkCodePlacement bytes s.pc s.mem) :
    ChunkCodePlacement bytes actual.pc actual.mem ∧
      ∀ j < byteLength bytes + 2, sc.protected (actual.pc + BitVec.ofNat 64 j) := by
  subst s
  change ChunkCodePlacement bytes actual.pc (restrictMem sc actual.mem) at placed
  exact ⟨raw_placement placed, fun j fits => (restricted_scope sc actual.mem).exec _
    ((allPerm_true_iff _ _ _ _).mp placed.executable j fits)⟩

private theorem data_ram {sc : BorrowScope} {events : List (List Access)}
    (rights : ∀ e ∈ events, ∀ a ∈ e, CallAccess sc (memoryEvent a))
    (ram : ∀ p, sc.protected p → RAMWindow p 1) :
    ∀ e ∈ events, ∀ a ∈ e, a.isData = true → RAMWindow a.span.1 a.span.2 :=
  fun e seen a inside => data_window_of_scope (rights e seen a inside) ram

set_option maxRecDepth 100000 in
open Crypto.BlsFpInverse.RISCV64.Standard in
private theorem retire_link {sc : BorrowScope} {base : Addr} {env : MemorySchedule sc.protected}
    {s current : CPU} (tick : Nat)
    (pc : s.pc = base + 46#64) (aligned : base.toNat % 2 = 0)
    (code : loaded Crypto.BlsFpInverse.Standard.riscvInstructions base s)
    (placement : ChunkCodePlacement Crypto.BlsFpInverse.Standard.riscvInstructions base s.mem)
    (held : ∀ j < byteLength Crypto.BlsFpInverse.Standard.riscvInstructions + 2, sc.protected (base + BitVec.ofNat 64 j))
    (agreement : BorrowAgreement sc.protected s current)
    {machine : Machine} (board : ScalarBoard machine) (related : StateAgrees machine current) :
    ∃ final actual, stepScalar.run (resumeRAM machine (env.advance tick current)) =
        .ok (some linkInstruction) final ∧
      actual = linkStep (current.write (env.advance tick current)) ∧ StateAgrees final actual ∧
      SystemRegistersAgree machine final ∧ BorrowAgreement sc.protected (linkStep s) actual := by
  let live := current.write (env.advance tick current)
  let resumed := resumeRAM machine (env.advance tick current)
  have liveScope : BorrowAgreement sc.protected s live :=
    agreement.trans ⟨rfl, rfl, env.preserves tick current⟩
  have livePC : live.pc = base + 46#64 := liveScope.pc.symm.trans pc
  have incEven : live.pc.toNat % 2 = 0 := by
    rw [livePC, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64), Nat.add_mod, aligned]
    decide
  have incoming (j : Nat) (fits : j < byteLength Crypto.BlsFpInverse.Standard.riscvInstructions + 2) :=
    liveScope.memory _ (held j fits)
  have liveCode : loaded Crypto.BlsFpInverse.Standard.riscvInstructions base live := by
    intro j fit
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (incoming j (by omega)).symm)).trans (code j fit)
  have place : ChunkCodePlacement Crypto.BlsFpInverse.Standard.riscvInstructions base live.mem := by
    refine ⟨placement.window, ?_, placement.packed⟩
    rw [← canExec_cells_eq s.mem live.mem _ _ incoming]
    exact placement.executable
  have liveView : StateAgrees resumed live := resumeRAM_registers machine current _ related.regs
  have resumedSystem : SystemRegistersAgree machine resumed := fun _ _ => rfl
  obtain ⟨final, retire, view, stable⟩ :=
    linked_sail_step livePC incEven liveCode place (board.of_system resumedSystem) liveView
  have agreement_step {x y : CPU} (same : BorrowAgreement sc.protected x y) :
      BorrowAgreement sc.protected (linkStep x) (linkStep y) := by
    have link : x.reg 1#5 = y.reg 1#5 := by unfold CPU.reg; rw [same.registers]
    unfold linkStep
    refine ⟨?_, ?_, same.memory⟩
    · change (x.reg 1#5 + _) &&& _ = (y.reg 1#5 + _) &&& _
      rw [link]
    · simp only [CPU.put, same.pc, same.registers]
  exact ⟨final, linkStep live, retire, rfl, view, resumedSystem.trans stable, agreement_step liveScope⟩

open Crypto.BlsFpInverse.RISCV64.Standard
  (linkInstruction powerEntry entered prepare link_effect prelude_access tail_access prelude_permissions
    prelude_valid prelude_decode tail_valid tail_decode schedule_owned_segment)
open Crypto.SHA512Block.RISCV64 (SegmentAccess)

private theorem inverse_execution {sc : BorrowScope} {base : Addr} {c : FpInvocation base}
    {events : List (List Access)} {small : CPU} {env : MemorySchedule sc.protected}
    (run : Crypto.BlsFpInverse.RISCV64.Standard.Native c events small)
    (start serial actual : CPU) (pc : serial.pc = inverseBase start)
    (seen : c.cpu = view sc serial) (agreement : BorrowAgreement sc.protected serial actual)
    (shared : ∀ p, (Crypto.BlsFpInverse.RISCV64.Standard.scope base c.cpu).protected p → sc.protected p)
    (codeReadOnly : ∀ p, (Crypto.BlsFpInverse.RISCV64.Standard.inverseArea base).Contains p → ¬sc.exclusive p)
    (rights : ScopedPermissions sc c.cpu.mem) (ram : ∀ p, sc.protected p → RAMWindow p 1)
    (tick : Nat) {machine : Machine} (board : ScalarBoard machine) (related : StateAgrees machine actual) :
    ∃ serialOut actualOut final,
      FullPath start serial events serialOut ∧
      InverseSchedule env (inverseBase start) tick machine actual events final actualOut ∧
      small = view sc serialOut ∧ (∀ p, ¬sc.exclusive p → serialOut.mem.cells p = serial.mem.cells p) ∧
      StateAgrees final actualOut ∧ SystemRegistersAgree machine final ∧
      BorrowAgreement sc.protected serialOut actualOut := by
  cases run with
  | @call s front middle back before power powered after =>
    obtain ⟨prologue, rawBefore, viewEntry, changesEntry⟩ := restore_poly (scope := sc) before serial seen
    have aligned : c.cpu.pc.toNat % 2 = 0 := c.pc.symm ▸ c.codeAligned
    have marked : powerEntry c.cpu = view sc (linkStep prologue) := by
      rw [← link_effect c.cpu aligned, viewEntry]
      rfl
    obtain ⟨poweredOut, rawPower, viewPower, changesPower⟩ := restore_power (scope := sc) power (linkStep prologue) marked
    obtain ⟨serialOut, rawAfter, same, changesTail⟩ := restore_poly (scope := sc) after poweredOut viewPower
    have sameEntry : c.cpu.pc = serial.pc := by rw [seen]; rfl
    have sameBase : base = serial.pc := c.pc.symm.trans sameEntry
    have samePower : s.pc = poweredOut.pc := by rw [viewPower]; rfl
    rw [sameBase] at rawPower
    rw [sameEntry] at rawBefore
    rw [samePower] at rawAfter
    have beforeAccess := prelude_access c
    have afterAccess := tail_access powered
    have entryWindow := raw_window seen beforeAccess.placement
    have returnWindow := raw_window viewPower afterAccess.placement
    have entryCode := beforeAccess.imageBytes
    have tailCode := afterAccess.imageBytes
    rw [seen] at entryCode
    rw [viewPower] at tailCode
    have entryRights := before.borrowed_accesses rights
    have tailRights := after.borrowed_accesses (rights.preserved powered.permission)
    have midRights := power.borrowed (rights.preserved (prelude_permissions c.cpu))
    obtain ⟨mEntry, afterEntry, first, entryView, entryStable, entryAgrees⟩ :=
      schedule_owned_segment (env := env) rawBefore (raw_loaded entryCode) entryWindow.1
        entryWindow.2 entryRights (data_ram entryRights ram) tick agreement prelude_valid prelude_decode board related
    have linkPC : prologue.pc = base + 46#64 :=
      (congrArg CPU.pc viewEntry).symm.trans ((prepare c.cpu).pc.trans (by rw [c.pc]))
    have holds (j : Nat) (fit : j < byteLength Crypto.BlsFpInverse.Standard.riscvInstructions + 2) :
        sc.protected (base + BitVec.ofNat 64 j) :=
      shared _ (.inl (.inl (caller_region_contains_offset (Crypto.BlsFpInverse.RISCV64.Standard.inverseArea base) c.inversePlacement.window.noWrap j fit)))
    have fullCode := c.inverseCode
    have fullPlacement := c.inversePlacement
    rw [seen] at fullCode fullPlacement
    have sameCells (j : Nat) (fit : j < byteLength Crypto.BlsFpInverse.Standard.riscvInstructions + 2) :
        prologue.mem.cells (base + BitVec.ofNat 64 j) = serial.mem.cells (base + BitVec.ofNat 64 j) := by
      apply changesEntry
      exact codeReadOnly _ (caller_region_contains_offset (Crypto.BlsFpInverse.RISCV64.Standard.inverseArea base) c.inversePlacement.window.noWrap j fit)
    have linkCode : loaded Crypto.BlsFpInverse.Standard.riscvInstructions base prologue := by
      intro j fits
      exact (congrArg UInt8.ofBitVec (read8_of_cell _ (sameCells j (by omega)))).trans (raw_loaded fullCode j fits)
    have linkPlacement : ChunkCodePlacement Crypto.BlsFpInverse.Standard.riscvInstructions base prologue.mem := by
      have raw := raw_placement fullPlacement
      exact ⟨raw.window, (canExec_cells_eq _ _ _ _ sameCells).trans raw.executable, raw.packed⟩
    obtain ⟨mPower, enteredChild, link, enteredEq, childView, linkStable, childAgrees⟩ :=
      retire_link (env := env) (tick + front.length) linkPC c.codeAligned linkCode linkPlacement holds
        entryAgrees (board.of_system entryStable) entryView
    have childHeld := power_held c
    have heldPower : Crypto.BlsFpPow.RISCV64.Standard.CodeHeld (powAt base) sc.protected :=
      ⟨fun j fit => shared _ (childHeld.wrapper j fit), fun j fit => shared _ (childHeld.product j fit)⟩
    rw [sameBase] at heldPower
    obtain ⟨afterChild, midSchedule, midAgrees⟩ :=
      rawPower.schedule env heldPower midRights (tick + front.length + 1) enteredChild childAgrees
    obtain ⟨mReturn, childRun, afterView, powerStable⟩ := midSchedule.to_sail
      ⟨heldPower, ram⟩ midRights (board.of_system (entryStable.trans linkStable)) childView
    obtain ⟨final, out, last, outView, tailStable, outAgrees⟩ :=
      schedule_owned_segment (env := env) rawAfter (raw_loaded tailCode) returnWindow.1
        returnWindow.2 tailRights (data_ram tailRights ram) (tick + front.length + 1 + middle.length)
        midAgrees tail_valid tail_decode (board.of_system ((entryStable.trans linkStable).trans powerStable)) afterView
    have origin : base = inverseBase start := sameBase.trans pc
    refine ⟨serialOut, out, final, ?_, ?_,
      same, ?_, outView, ((entryStable.trans linkStable).trans powerStable).trans tailStable, outAgrees⟩
    · rw [sameBase]
      exact .inverse pc rawBefore rawPower rawAfter
    · rw [← origin]
      exact ⟨⟨front, middle, back, mEntry, mPower, mReturn, afterEntry, enteredChild, afterChild,
        rfl, first, link, enteredEq, childRun, last⟩⟩
    · exact fun p away => (changesTail p away).trans ((changesPower p away).trans (changesEntry p away))

private theorem wrapper_execution {base : Addr} {c : Caller base} {s t serial actual : CPU}
    {events : List (List Access)} {env : MemorySchedule (scope c.cpu).protected}
    (run : Crypto.P256.ModAdd.RISCV64.Linked.Replay Image.wrapper.bytes c.cpu.pc s events t)
    (ctx : Context (clip c) s) (seen : s = view (scope c.cpu) serial)
    (agreement : BorrowAgreement (scope c.cpu).protected serial actual)
    (ram : ∀ p, (scope c.cpu).protected p → RAMWindow p 1)
    (tick : Nat) {machine : Machine} (board : ScalarBoard machine) (related : StateAgrees machine actual) :
    ∃ serialOut actualOut final, FullPath c.cpu serial events serialOut ∧
      SailPath env c.cpu.pc tick machine actual events final actualOut ∧
      t = view (scope c.cpu) serialOut ∧
      (∀ p, ¬(scope c.cpu).exclusive p → serialOut.mem.cells p = serial.mem.cells p) ∧
      StateAgrees final actualOut ∧ SystemRegistersAgree machine final ∧
      BorrowAgreement (scope c.cpu).protected serialOut actualOut := by
  let sc := scope c.cpu
  obtain ⟨serialOut, full, aligned, frame⟩ := restore_replay run serial seen
  have owned := run.borrowed_accesses ((clip c).permissions.preserved ctx.permissions)
  have held (j : Nat) (fit : j < byteLength Image.wrapper.bytes + 2) :
      sc.protected (c.cpu.pc + BitVec.ofNat 64 j) := image_held (clip c) .wrapper j fit
  obtain ⟨actualOut, scheduled, agreementOut⟩ := full.scheduled env tick agreement
    (fun e hit a member => within_scope (owned e hit a member)) (fun j fit => held j (by omega))
  have code := ctx.mapped.code .wrapper
  rw [seen] at code
  have checks := wrapper_sail
  have placed : ScheduledCode env Image.wrapper.bytes c.cpu.pc actual := by
    refine ⟨?_, ⟨(c.placement .wrapper).window, ?_, checks.packed⟩, fun j fits => held j (by omega), ?_⟩
    · intro j fit
      exact (congrArg UInt8.ofBitVec (read8_of_cell _ (agreement.memory _ (held j (by omega))).symm)).trans
        (raw_loaded code j fit)
    · have atSerial := ctx.mapped.exec .wrapper
      rw [seen] at atSerial
      change (restrictMem sc serial.mem).canExec c.cpu.pc (byteLength Image.wrapper.bytes + 2) = true at atSerial
      rw [restricted_exec held] at atSerial
      exact (canExec_cells_eq _ _ _ _ (fun j fits => agreement.memory _ (held j fits))).symm.trans atSerial
    · intro pos cpu exec
      exact (canExec_cells_eq _ _ _ _ (fun j fits => env.preserves pos cpu _ (held j fits))).symm.trans exec
  obtain ⟨final, retired, physical, stable⟩ := scheduled.to_sail checks placed ram owned board related
  exact ⟨serialOut, actualOut, final, .segment full, .segment retired, aligned, frame, physical, stable, agreementOut⟩

private theorem full_execution {base : Addr} {c : Caller base} {s t : CPU} {events}
    (run : Native (clip c) s events t) {env : MemorySchedule (scope c.cpu).protected}
    (ram : ∀ p, (scope c.cpu).protected p → RAMWindow p 1)
    (tick : Nat) {machine : Machine} {serial actual : CPU}
    (seen : s = view (scope c.cpu) serial)
    (agrees : BorrowAgreement (scope c.cpu).protected serial actual)
    (board : ScalarBoard machine) (related : StateAgrees machine actual) :
    ∃ serialOut actualOut final, FullPath c.cpu serial events serialOut ∧
      SailPath env c.cpu.pc tick machine actual events final actualOut ∧
      t = view (scope c.cpu) serialOut ∧
      (∀ p, ¬(scope c.cpu).exclusive p → serialOut.mem.cells p = serial.mem.cells p) ∧
      StateAgrees final actualOut ∧ SystemRegistersAgree machine final ∧
      BorrowAgreement (scope c.cpu).protected serialOut actualOut := by
  induction run generalizing tick machine serial actual with
  | nil => exact ⟨serial, actual, machine, .nil _, .nil _ _ _, seen, fun _ _ => rfl, related, fun _ _ => rfl, agrees⟩
  | segment ctx ordinary run =>
    cases ordinary
    exact wrapper_execution (c := c) run ctx seen agrees ram tick board related
  | @inverse start finish off trace entry ctx even canonical run =>
    have beforePC : start.pc = serial.pc := by rw [seen]; rfl
    have pc := beforePC.symm.trans entry.pc
    have held := inverse_held (clip c) entry
    have readOnly (p : Addr) (inside : (Crypto.BlsFpInverse.RISCV64.Standard.inverseArea (inverseBase c.cpu)).Contains p) :
        ¬(scope c.cpu).exclusive p := fun wrote => c.separated p wrote (.inl ⟨.inverse, inside⟩)
    obtain ⟨serialOut, out, final, full, sail, outcome, footprint, physical, system, agreement⟩ :=
      inverse_execution (env := env) run c.cpu serial actual pc seen agrees held readOnly
        ((clip c).permissions.preserved ctx.permissions) ram tick board related
    exact ⟨serialOut, out, final, full, .inverse sail, outcome, footprint, physical, system, agreement⟩
  | @multiply start finish trace ctx pc run =>
    obtain ⟨outSerial, raw, endpoint, footprint⟩ := restore_poly (scope := scope c.cpu) run serial seen
    have samePC : start.pc = serial.pc := by rw [seen]; rfl
    rw [samePC] at raw
    have code := ctx.mapped.code .multiply
    have placed := ctx.placement .multiply
    change Crypto.Poly1305.RISCV64.loaded Crypto.BlsFpMul.Standard.riscvInstructions (multiplyBase c.cpu) start at code
    change ChunkCodePlacement Crypto.BlsFpMul.Standard.riscvInstructions (multiplyBase c.cpu) start.mem at placed
    have atProduct : start.pc = multiplyBase c.cpu := pc
    rw [← atProduct] at code placed
    have data := raw_window seen placed
    rw [seen] at code
    have rights := run.borrowed_accesses ((clip c).permissions.preserved ctx.permissions)
    obtain ⟨final, out, retired, physical, system, agreement⟩ :=
      schedule_owned_segment (env := env) raw (raw_loaded code) data.1 data.2 rights (data_ram rights ram)
        tick agrees Crypto.BlsFpMul.RISCV64.StandardCall.operand_forms
          Crypto.BlsFpMul.RISCV64.StandardCall.sail_certificate board related
    exact ⟨outSerial, out, final, .multiply (samePC.symm.trans pc) raw, .multiply retired,
      endpoint, footprint, physical, system, agreement⟩
  | @append s mid t head rest _ _ ihHead ihRest =>
    obtain ⟨middle, now, m, fullHead, sailHead, seenMid, frameHead, physical, stable, agreement⟩ :=
      ihHead tick seen agrees board related
    obtain ⟨outSerial, out, final, fullRest, sailRest, same, frameTail, view, tailStable, relation⟩ :=
      ihRest (tick + head.length) seenMid agreement (board.of_system stable) physical
    exact ⟨outSerial, out, final, .append fullHead fullRest, .append sailHead sailRest, same,
      fun p off => (frameTail p off).trans (frameHead p off), view, stable.trans tailStable, relation⟩

structure Result {base : Addr} (c : Caller base) (out : CPU) : Prop where
  value : outputValue c.cpu out = reference (inputPoint c.cpu)
  status : out.reg 10#5 = 0#64
  returns : out.pc = c.cpu.reg 1#5
  stack : out.reg 2#5 = c.cpu.reg 2#5
  link : out.reg 1#5 = c.cpu.reg 1#5
  regs : Kept c.cpu out
  frame : ∀ p, (scope c.cpu).protected p → ¬(scope c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p

def Scheduled {base : Addr} (c : Caller base) (env : Environment c)
    (events : List (List Access)) (out : CPU) : Prop :=
  (∃ final, SailPath env.schedule c.cpu.pc 0 env.machine c.cpu events final out ∧
    StateAgrees final out ∧ SystemRegistersAgree env.machine final) ∧
  ∃ serial, FullPath c.cpu c.cpu events serial ∧
    ∀ p, ¬(scope c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p

private theorem input_agrees {base : Addr} (c : Caller base) :
    inputPoint (clip c).cpu = inputPoint c.cpu := by
  simp only [inputPoint, inputWords, show (clip c).cpu = view (scope c.cpu) c.cpu from rfl,
    Crypto.BlsFp6Mul.RISCV64.view_mem, read_view]
  rfl

private theorem realize {base : Addr} (c : Caller base) (env : Environment c)
    {out : CPU} {events : List (List Access)} (path : Native (clip c) (clip c).cpu events out)
    (result : SerialResult (clip c) out) :
    ∃ actual, Scheduled c env events actual ∧ Result c actual ∧
      ∀ e ∈ events, ∀ a ∈ e.map memoryEvent, CallAccess (scope c.cpu) a := by
  obtain ⟨serial, actual, final, full, execution, same, footprint, physical, system, agrees⟩ :=
    full_execution path env.ram 0 rfl (BorrowAgreement.refl _ _) env.board env.initial
  have reg (r : Reg) : actual.reg r = out.reg r := by
    rw [same]
    change actual.reg r = serial.reg r
    unfold CPU.reg
    rw [agrees.registers]
  have pc : actual.pc = out.pc := by rw [same]; exact agrees.pc.symm
  have value : outputValue c.cpu actual = reference (inputPoint c.cpu) := by
    rw [← input_agrees c, ← result.value, same]
    change outputValue c.cpu actual = outputValue c.cpu (view (scope c.cpu) serial)
    have serialOutput : outputValue c.cpu (view (scope c.cpu) serial) = outputValue c.cpu serial := by
      unfold outputValue read
      change ((readLimbs (restrictMem (scope c.cpu) serial.mem) _).value,
        (readLimbs (restrictMem (scope c.cpu) serial.mem) _).value) = _
      rw [read_view, read_view]
    rw [serialOutput]
    exact (output_agreement (clip c) agrees).symm
  refine ⟨actual, ⟨⟨final, execution, physical, system⟩, serial, full, footprint⟩,
    ⟨value, (reg _).trans result.status, pc.trans result.returns,
      (reg _).trans result.stack, (reg _).trans result.link, fun r kept => (reg r).trans (result.regs r kept), ?_⟩, ?_⟩
  · intro p held outside
    exact (agrees.memory p held).symm.trans (footprint p outside)
  · intro e seen a found
    obtain ⟨access, member, rfl⟩ := List.mem_map.mp found
    exact path.borrowed e seen access member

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
  costed := fun c env cost events out total => Scheduled c env events out ∧ total = (events.map cost).sum
  samePublic := fun c d => Public c.cpu d.cpu

namespace bls_g1_affine
def requirements : Stateless.Requirements := specification.requirements
theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun h => h.1)
  · intro base c env
    obtain ⟨_, _, events, bound, path, _, facts, _⟩ := paired (clip c) (clip c) ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨out, scheduled, result, accesses⟩ := realize c env path facts
    exact ⟨out, events, scheduled, bound, result, accesses⟩
  · intro base c d envC envD same cost
    obtain ⟨_, _, events, _, head, tail, left, right⟩ :=
      paired (clip c) (clip d) ⟨same.input, same.output, same.stack, same.link⟩
    obtain ⟨outC, runC, _, _⟩ := realize c envC head left
    obtain ⟨outD, runD, _, _⟩ := realize d envD tail right
    exact ⟨outC, outD, events, (events.map cost).sum, ⟨runC, rfl⟩, ⟨runD, rfl⟩⟩
end bls_g1_affine

end Crypto.BlsG1Affine.RISCV64.Ambient
