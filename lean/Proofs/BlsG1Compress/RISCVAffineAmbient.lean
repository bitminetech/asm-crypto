import Proofs.BlsG1Affine.RISCVAmbient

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

open Crypto.Poly1305.RISCV64
open Crypto.BlsFpInverse.RISCV64.Standard (callEvents preludeImage entry linkStep powAt tailImage finish)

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

private theorem wrapper_execution {base : Addr} {c : Invocation base} {s t serial actual : CPU}
    {events : List (List Access)} {env : MemorySchedule c.ambient.protected}
    (run : Crypto.P256.ModAdd.RISCV64.Linked.Replay Image.wrapper.bytes c.cpu.pc s events t)
    (ctx : Context c s) (seen : s = view c.ambient serial)
    (agreement : BorrowAgreement c.ambient.protected serial actual)
    (ram : ∀ p, c.ambient.protected p → RAMWindow p 1)
    (tick : Nat) {machine : Machine} (board : ScalarBoard machine) (related : StateAgrees machine actual) :
    ∃ serialOut actualOut final, FullPath c.cpu serial events serialOut ∧
      SailPath env c.cpu.pc tick machine actual events final actualOut ∧
      t = view c.ambient serialOut ∧
      (∀ p, ¬c.ambient.exclusive p → serialOut.mem.cells p = serial.mem.cells p) ∧
      StateAgrees final actualOut ∧ SystemRegistersAgree machine final ∧
      BorrowAgreement c.ambient.protected serialOut actualOut := by
  let sc := c.ambient
  obtain ⟨serialOut, full, aligned, frame⟩ := restore_replay run serial seen
  have owned := run.borrowed_accesses (c.permissions.preserved ctx.permissions)
  have held (j : Nat) (fit : j < byteLength Image.wrapper.bytes + 2) :
      sc.protected (c.cpu.pc + BitVec.ofNat 64 j) := image_held c .wrapper j fit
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

theorem full_execution {base : Addr} {c : Invocation base} {s t : CPU} {events}
    (run : Native c s events t) {env : MemorySchedule c.ambient.protected}
    (inverseCodeReadOnly : ∀ p, (Crypto.BlsFpInverse.RISCV64.Standard.inverseArea (inverseBase c.cpu)).Contains p →
      ¬c.ambient.exclusive p)
    (ram : ∀ p, c.ambient.protected p → RAMWindow p 1)
    (tick : Nat) {machine : Machine} {serial actual : CPU}
    (seen : s = view c.ambient serial)
    (agrees : BorrowAgreement c.ambient.protected serial actual)
    (board : ScalarBoard machine) (related : StateAgrees machine actual) :
    ∃ serialOut actualOut final, FullPath c.cpu serial events serialOut ∧
      SailPath env c.cpu.pc tick machine actual events final actualOut ∧
      t = view c.ambient serialOut ∧
      (∀ p, ¬c.ambient.exclusive p → serialOut.mem.cells p = serial.mem.cells p) ∧
      StateAgrees final actualOut ∧ SystemRegistersAgree machine final ∧
      BorrowAgreement c.ambient.protected serialOut actualOut := by
  induction run generalizing tick machine serial actual with
  | nil => exact ⟨serial, actual, machine, .nil _, .nil _ _ _, seen, fun _ _ => rfl, related, fun _ _ => rfl, agrees⟩
  | segment ctx ordinary run =>
    cases ordinary
    exact wrapper_execution (c := c) run ctx seen agrees ram tick board related
  | @inverse start finish off trace entry ctx even canonical run =>
    have beforePC : start.pc = serial.pc := by rw [seen]; rfl
    have pc := beforePC.symm.trans entry.pc
    have held := inverse_held c entry
    obtain ⟨serialOut, out, final, full, sail, outcome, footprint, physical, system, agreement⟩ :=
      inverse_execution (env := env) run c.cpu serial actual pc seen agrees held inverseCodeReadOnly
        (c.permissions.preserved ctx.permissions) ram tick board related
    exact ⟨serialOut, out, final, full, .inverse sail, outcome, footprint, physical, system, agreement⟩
  | @multiply start finish trace ctx pc run =>
    obtain ⟨outSerial, raw, endpoint, footprint⟩ := restore_poly (scope := c.ambient) run serial seen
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
    have rights := run.borrowed_accesses (c.permissions.preserved ctx.permissions)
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

end Crypto.BlsG1Affine.RISCV64.Ambient
