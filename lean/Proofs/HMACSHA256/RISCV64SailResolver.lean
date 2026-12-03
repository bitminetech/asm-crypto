import Proofs.HMACSHA256.RISCV64SailProjection
import Proofs.HMACSHA256.RISCV64SailCall
import Proofs.RISCV64.SailExecution
import Proofs.RISCV64.LoadedExecution
import Models.RISCV64SailWindow
import Proofs.HMACSHA256.RISCV64SailAcceptedOffsets

namespace Crypto.HMACSHA256.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort Crypto.Baseline
open LeanRV64D LeanRV64D.Functions

/-- Existing borrow ownership places every byte of an observed data access
in ordinary RAM when the caller's whole protected scope is in that window.
The legacy access check supplies natural alignment. -/
theorem dataPlacement_of_owned {m : Crypto.RISCV64.Memory} {scope : BorrowScope} (a : Access)
    (memory : ∀ p, scope.protected p → 0x80000000 ≤ p.toNat ∧ p.toNat < 0x100000000)
    (owned : CallAccess scope (memoryEvent a)) (enabled : a.permitted m = true)
    (data : a.isData = true) : DataPlacement a := by
  have within := within_scope owned
  cases a with
  | fetch => simp [Access.isData] at data
  | read address w =>
    refine ⟨RAMWindow.of_bytes (fun j hj => ?_), ?_⟩
    · obtain ⟨lo, hi⟩ := memory _ (within j hj)
      change (address + BitVec.ofNat 64 j).toNat < 0x100000000 at hi
      exact ⟨lo, by omega⟩
    · simp only [Access.permitted, Bool.and_eq_true] at enabled
      exact beq_iff_eq.mp enabled.1
  | write address w =>
    refine ⟨RAMWindow.of_bytes (fun j hj => ?_), ?_⟩
    · obtain ⟨lo, hi⟩ := memory _ (within j hj)
      change (address + BitVec.ofNat 64 j).toNat < 0x100000000 at hi
      exact ⟨lo, by omega⟩
    · simp only [Access.permitted, Bool.and_eq_true] at enabled
      exact beq_iff_eq.mp enabled.1

/-- Data and fetch placement needed by a single linked local instruction.
The decoder certificate and scalar operand facts are independent of Sail's
integer-register contents. -/
structure LocalSailStep (base : Addr) (config : Machine) (r : Routine) (s : CPU) (op : Op) : Prop where
  fetch : ExactFetchPlacement s.mem s.pc
  jumpAligned : ∀ d displacement, op = .jal d displacement →
    Sail.BitVec.access (s.pc + displacement) 0 = 0#1
  decode : ∀ m, SystemRegistersAgree config m → ∃ bytes ast,
    op.width = bytes ∧ 2 ≤ bytes ∧
    decodeResult m (fun idx => r.image[idx]!.toBitVec)
        (s.pc - routineAddress base r).toNat r.image.size = some (bytes, .ok ast m) ∧
    hmacInstruction (bytes, ast) = some op ∧
    (∀ reference, shaInstruction (bytes, ast) = some reference →
      validOperands reference.op = true ∧
        (∀ a ∈ reference.op.accesses s, DataPlacement a) ∧
        (∀ a ∈ reference.op.accesses s, a.permitted s.mem = true))

private theorem op_access_isData (op : Crypto.RISCV64.Op) (s : CPU) (a : Access)
    (seen : a ∈ op.accesses s) : a.isData = true := by
  cases op <;> simp_all [Crypto.RISCV64.Op.accesses, Access.isData]

/-- Image facts used by a linked instruction. They concern instruction
boundaries and encoded operands, and contain no execution or data outcomes. -/
structure LocalDecodeCertificate (base : Addr) (config : Machine)
    (r : Routine) (s : CPU) (op : Op) : Prop where
  decode : ∀ m, SystemRegistersAgree config m → ∃ bytes ast,
    op.width = bytes ∧ 2 ≤ bytes ∧
    decodeResult m (fun idx => r.image[idx]!.toBitVec)
      (s.pc - routineAddress base r).toNat r.image.size = some (bytes, .ok ast m) ∧
    hmacInstruction (bytes, ast) = some op ∧
    (∀ reference, shaInstruction (bytes, ast) = some reference →
      op = .scalar reference ∧ validOperands reference.op = true)
  jumpImmediate : ∀ d displacement, op = .jal d displacement → displacement.toNat % 2 = 0

/-- All admitted offsets of an HMAC body have checked Sail decode and
operand evidence, including offsets in the middle of a legacy word. -/
theorem LocalDecodeCertificate.hmac_body {base : Addr} {config : Machine} {r : Routine}
    {s : CPU} {op : Op} (body : HMACBody r) (board : ScalarBoard config)
    (fetched : r.fetch (decodeAt r) Op.width (routineAddress base r) s.pc s.mem.read8 = some op) :
    LocalDecodeCertificate base config r s op := by
  obtain ⟨legacy, _, _⟩ := linked_fetch_bytes r base s op fetched
  have inside : (s.pc - routineAddress base r).toNat < r.image.size := by
    by_contra outside
    unfold Routine.fetch at fetched
    simp only [guard, if_neg outside, Bind.bind, Option.bind] at fetched
    contradiction
  refine ⟨?_, ?_⟩
  · intro m same
    obtain ⟨bytes, ast, width, minimum, decode, projected, arithmetic, jump⟩ :=
      certified_hmac_decode body inside legacy m (board.of_system same).decode
    refine ⟨bytes, ast, width, minimum, decode, projected, ?_⟩
    intro reference shared
    have sameOp := hmac_projection_shared bytes ast op reference projected
      (fun d imm eq => (jump d imm eq).1) shared
    exact ⟨sameOp, arithmetic reference sameOp⟩
  · intro dst disp shape
    obtain ⟨_, _, _, _, _, _, _, jump⟩ :=
      certified_hmac_decode body inside legacy config board.decode
    exact (jump dst disp shape).2

/-- Convert the caller's ordinary placement, legacy access grants, and linked
decoder certificate into a local Sail step certificate. -/
theorem LocalSailStep.of_owned {base : Addr} {config : Machine} {r : Routine}
    {s : CPU} {op : Op} {scope : BorrowScope}
    (memory : ∀ p, scope.protected p → 0x80000000 ≤ p.toNat ∧ p.toNat < 0x100000000)
    (owned : ∀ a ∈ op.accesses s, CallAccess scope (memoryEvent a))
    (enabled : (op.accesses s).all (Access.permitted s.mem) = true)
    (fetch : ExactFetchPlacement s.mem s.pc)
    (static : LocalDecodeCertificate base config r s op) :
    LocalSailStep base config r s op := by
  refine ⟨fetch, ?_, ?_⟩
  · intro d displacement same
    apply halfwordAddress
    have pc := fetch.1
    have off := static.jumpImmediate d displacement same
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]
    omega
  · intro m same
    obtain ⟨bytes, ast, width, minWidth, decoded, projected, shared⟩ := static.decode m same
    refine ⟨bytes, ast, width, minWidth, decoded, projected, ?_⟩
    intro reference common
    obtain ⟨rfl, valid⟩ := shared reference common
    refine ⟨valid, ?_, ?_⟩
    · intro a seen
      have hit : a ∈ (Op.scalar reference).accesses s := List.mem_cons_of_mem _ seen
      exact dataPlacement_of_owned a memory (owned a hit) (List.all_eq_true.mp enabled a hit)
        (op_access_isData _ _ _ seen)
    · intro a seen
      exact List.all_eq_true.mp enabled a (List.mem_cons_of_mem _ seen)

theorem LocalSailStep.resolve {base : Addr} {config : Machine} {r : Routine} {s : CPU} {op : Op}
    (h : LocalSailStep base config r s op) (board : ScalarBoard config)
    (fetched : r.fetch (decodeAt r) Op.width (routineAddress base r) s.pc s.mem.read8 = some op)
    {m : Machine} (same : SystemRegistersAgree config m) (view : StateAgrees m s) :
    ∃ ast, ScheduledStep m s (op.step s) ast := by
  obtain ⟨bytes, ast, width, widthMin, certificate, projection, shared⟩ :=
    h.decode m same
  have actual := board.of_system same
  have retired := hmac_retiresTo_at_placement m s view actual h.fetch.1 bytes ast op
    projection width h.jumpAligned shared
  refine ⟨ast, hmac_scheduled_step_of_image r base m s op ast bytes fetched width widthMin certificate
    actual.bare (halfwordAddress s.pc h.fetch.1) actual.compressed
    (actual.exactFetchGrants h.fetch) retired⟩

/-- The linked HMAC step relation calls SHA-256's successful legacy
instruction transition. Apply the proved Sail image simulation to that same
transition, without inserting a second model of the helper call. -/
theorem checkedSHA_step_sail {base : Addr} {m : Machine} {s after : CPU}
    {ev : List Access} {returned : Bool}
    (board : ScalarBoard m) (view : StateAgrees m s)
    (step : checkedStep base s = some (after, ev, returned))
    (loaded : ImageLoaded base s.mem)
    (certificate : SHAImageDecodeAt m (s.pc - base).toNat)
    (fetchPlace : FetchPlacement s.mem s.pc)
    (placement : ∀ i, fetched base s = some i → validOperands i.op = true ∧
      ∀ a ∈ i.op.accesses s, DataPlacement a) :
    ∃ ast final, stepScalar.run m = .ok (some ast) final ∧
      StateAgrees final after ∧ SystemRegistersAgree m final := by
  cases decoded : fetched base s with
  | none => simp [checkedStep, decoded] at step
  | some i =>
    by_cases grants : (i.observations s).all (Access.permitted s.mem) = true
    · simp only [checkedStep, decoded, grants, if_true, Option.some.injEq, Prod.mk.injEq] at step
      obtain ⟨rfl, _, _⟩ := step
      obtain ⟨valid, data⟩ := placement i decoded
      have imageDecode : Crypto.RISCV64.decodeAt (s.pc - base).toNat = some i :=
        (fetch_loaded base s loaded).symm.trans decoded
      obtain ⟨ast, final, run, _, _, finalView, system⟩ :=
        imageStep board view loaded imageDecode certificate valid fetchPlace data grants
      exact ⟨ast, final, run, finalView, system⟩
    · simp [checkedStep, decoded, grants] at step

/-- The placement and image obligations for the SHA instruction currently
visited by a linked HMAC schedule. -/
structure SHASailStep (base : Addr) (config : Machine) (s : CPU) : Prop where
  loaded : ImageLoaded base s.mem
  decode : ∀ m, SystemRegistersAgree config m → SHAImageDecodeAt m (s.pc - base).toNat
  fetch : FetchPlacement s.mem s.pc
  placement : ∀ i, fetched base s = some i → validOperands i.op = true ∧
    ∀ a ∈ i.op.accesses s, DataPlacement a

theorem SHASailStep.of_owned {base : Addr} {config : Machine} {s after : CPU}
    {ev : List Access} {returned : Bool} {scope : BorrowScope}
    (step : checkedStep base s = some (after, ev, returned))
    (memory : ∀ p, scope.protected p → 0x80000000 ≤ p.toNat ∧ p.toNat < 0x100000000)
    (owned : ∀ a ∈ ev, CallAccess scope (memoryEvent a))
    (loaded : ImageLoaded base s.mem)
    (certificate : ∀ m, SystemRegistersAgree config m → SHAImageDecodeAt m (s.pc - base).toNat)
    (fetch : FetchPlacement s.mem s.pc)
    (valid : ∀ i, fetched base s = some i → validOperands i.op = true) :
    SHASailStep base config s := by
  refine ⟨loaded, certificate, fetch, ?_⟩
  intro i decoded
  refine ⟨valid i decoded, ?_⟩
  intro a seen
  by_cases enabled : (i.observations s).all (Access.permitted s.mem) = true
  · have eq : i.observations s = ev := by
      have hresult : some (i.step s, i.observations s, i.op == .ret) =
          some (after, ev, returned) := by simpa [checkedStep, decoded, enabled] using step
      exact congrArg (fun t : CPU × List Access × Bool => t.2.1) (Option.some.inj hresult)
    have hit : a ∈ i.observations s := List.mem_cons_of_mem _ seen
    exact dataPlacement_of_owned a memory (owned a (eq ▸ hit))
      (List.all_eq_true.mp enabled a hit) (op_access_isData _ _ _ seen)
  · simp [checkedStep, decoded, enabled] at step

/-- Place the actual steps along a linked schedule in the configured Sail
memory map. No Sail execution relation is part of this evidence. -/
inductive PlacedSchedule (base : Addr) (config : Machine) {P : Addr → Prop}
    (env : MemorySchedule P) : Nat → CPU → List (List Access) → CPU → Prop where
  | nil (tick : Nat) (s : CPU) : PlacedSchedule base config env tick s [] s
  | localStep {tick : Nat} {s out : CPU} {r : Routine} {op : Op} {events : List (List Access)}
      (body : r ∈ localBodies)
      (fetched : r.fetch (decodeAt r) Op.width (routineAddress base r)
        (s.write (env.advance tick s)).pc (s.write (env.advance tick s)).mem.read8 = some op)
      (allowed : (op.accesses (s.write (env.advance tick s))).all
        (Access.permitted (s.write (env.advance tick s)).mem) = true)
      (place : LocalSailStep base config r (s.write (env.advance tick s)) op)
      (tail : PlacedSchedule base config env (tick + 1) (op.step (s.write (env.advance tick s))) events out) :
      PlacedSchedule base config env tick s (op.accesses (s.write (env.advance tick s)) :: events) out
  | sha {tick : Nat} {s next out : CPU} {ev : List Access} {events : List (List Access)} {returned : Bool}
      (checked : checkedStep (shaAddress base) (s.write (env.advance tick s)) =
        some (next, ev, returned))
      (place : SHASailStep (shaAddress base) config (s.write (env.advance tick s)))
      (tail : PlacedSchedule base config env (tick + 1) next events out) :
      PlacedSchedule base config env tick s (ev :: events) out

theorem PlacedSchedule.sailReady {base : Addr} {config : Machine} {P : Addr → Prop}
    {env : MemorySchedule P} {tick : Nat} {s out : CPU} {events : List (List Access)}
    (path : PlacedSchedule base config env tick s events out) (board : ScalarBoard config) :
    SailReady base env config tick s events out := by
  induction path with
  | nil tick s => exact .nil tick s
  | localStep body fetched allowed place tail ih =>
    exact .cons (.hmac body fetched allowed)
      (fun _ same view => place.resolve board fetched same view) ih
  | sha checked place tail ih =>
    exact .consRun (.sha checked) (fun m same view =>
      checkedSHA_step_sail (board.of_system same) view checked
        place.loaded (place.decode m same) place.fetch place.placement) ih

end Crypto.HMACSHA256.RISCV64
