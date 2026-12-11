import Proofs.BlsG1Affine.RISCVInverse
import Proofs.BlsFpInverse.RISCVStandardAmbient

namespace Crypto.BlsG1Affine.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFpInverse.RISCV64.Standard
open Crypto.BlsFpInverse.Standard (riscvInstructions)

set_option maxRecDepth 22000
set_option maxHeartbeats 6000000

structure InverseSchedule {authority : BorrowScope} (env : MemorySchedule authority.protected)
    (base : Addr) (tick : Nat) (machine : Machine) (initial : CPU) (events : List (List Access))
    (final : Machine) (out : CPU) : Prop where
  retires : ∃ front middle back mEntry mPower mReturn afterEntry enteredChild afterChild,
    events = front ++ (callEvents base ++ (middle ++ back)) ∧
    Crypto.BlsFpPow.RISCV64.Standard.ProductSail env tick machine initial front mEntry afterEntry ∧
    stepScalar.run (resumeRAM mEntry (env.advance (tick + front.length) afterEntry)) =
      .ok (some linkInstruction) mPower ∧
    enteredChild = linkStep (afterEntry.write (env.advance (tick + front.length) afterEntry)) ∧
    Crypto.BlsFpPow.RISCV64.Standard.SailPath env (tick + front.length + 1)
      mPower enteredChild middle mReturn afterChild ∧
    Crypto.BlsFpPow.RISCV64.Standard.ProductSail env (tick + front.length + 1 + middle.length)
      mReturn afterChild back final out

theorem power_held {base : Addr} (c : FpInvocation base) :
    Crypto.BlsFpPow.RISCV64.Standard.CodeHeld (powAt base)
      (Crypto.BlsFpInverse.RISCV64.Standard.scope base c.cpu).protected := by
  constructor
  · intro i fit
    exact .inl (.inr (.inl (caller_region_contains_offset (powerArea base)
      c.powerPlacement.window.noWrap i fit)))
  · intro i fit
    exact .inl (.inr (.inr (.inl (caller_region_contains_offset (productArea base)
      c.productPlacement.window.noWrap i fit))))

private theorem call_rights {authority : BorrowScope} {base : Addr} (c : FpInvocation base)
    (includes : ∀ p, (Crypto.BlsFpInverse.RISCV64.Standard.scope base c.cpu).protected p → authority.protected p)
    (g : List Access) (observed : g ∈ callEvents base) (a : Access) (member : a ∈ g) :
    CallAccess authority (memoryEvent a) := by
  obtain rfl := List.mem_singleton.mp observed
  obtain rfl := List.mem_singleton.mp member
  refine ⟨?_, by simp [memoryEvent], by simp [memoryEvent], by simp [memoryEvent]⟩
  intro p used
  change ∃ i < 4, p = (base + 46#64) + BitVec.ofNat 64 i at used
  obtain ⟨i, fits, rfl⟩ := used
  rw [BitVec.add_assoc, ← show BitVec.ofNat 64 46 = 46#64 from rfl, ← BitVec.ofNat_add]
  apply includes _ ∘ Or.inl ∘ Or.inl
  exact caller_region_contains_offset (inverseArea base)
    c.inversePlacement.window.noWrap (46 + i) (by change 46 + i < 84; omega)

theorem inverse_borrowed {authority : BorrowScope} {base : Addr} {c : FpInvocation base}
    {events : List (List Access)} {out : CPU} (run : Crypto.BlsFpInverse.RISCV64.Standard.Native c events out)
    (includes : ∀ p, (Crypto.BlsFpInverse.RISCV64.Standard.scope base c.cpu).protected p → authority.protected p)
    (rights : ScopedPermissions authority c.cpu.mem) :
    ∀ e ∈ events, ∀ a ∈ e, CallAccess authority (memoryEvent a) := by
  cases run with
  | @call s front middle back prologue power powered tail =>
    intro e observed a member
    simp only [List.mem_append] at observed
    rcases observed with h | h | h | h
    · exact prologue.borrowed_accesses rights e h a member
    · exact call_rights c includes e h a member
    · exact power.borrowed (rights.preserved (prelude_permissions c.cpu)) e h a member
    · exact tail.borrowed_accesses (rights.preserved powered.permission) e h a member

theorem retire_inverse {authority : BorrowScope} {base : Addr} {c : FpInvocation base}
    {events : List (List Access)} {serial : CPU} (run : Crypto.BlsFpInverse.RISCV64.Standard.Native c events serial)
    (includes : ∀ p, (Crypto.BlsFpInverse.RISCV64.Standard.scope base c.cpu).protected p → authority.protected p)
    (rights : ScopedPermissions authority c.cpu.mem) (env : MemorySchedule authority.protected)
    (tick : Nat) {current : CPU} (agrees : BorrowAgreement authority.protected c.cpu current)
    (ram : ∀ p, authority.protected p → RAMWindow p 1)
    {machine : Machine} (board : ScalarBoard machine) (related : StateAgrees machine current) :
    ∃ final out, InverseSchedule env base tick machine current events final out ∧ StateAgrees final out ∧
      SystemRegistersAgree machine final ∧ BorrowAgreement authority.protected serial out := by
  cases run with
  | @call s front middle back prologue power powered tail =>
    have childPermissions := rights.preserved (prelude_permissions c.cpu)
    have midRights := power.borrowed childPermissions
    have tailPermissions := rights.preserved powered.permission
    have pool := power_held c
    have held : Crypto.BlsFpPow.RISCV64.Standard.CodeHeld (powAt base) authority.protected :=
      ⟨fun i fit => includes _ (pool.wrapper i fit), fun i fit => includes _ (pool.product i fit)⟩
    obtain ⟨mEntry, afterEntry, first, entryView, entryStable, entryAgrees⟩ :=
      schedule_segment (env := env) (prelude_access c) prologue rights tick agrees prelude_valid prelude_decode board related
    obtain ⟨mPower, enteredChild, link, enteredEq, childView, linkStable, childAgrees⟩ :=
      schedule_link_enclosing c includes (env := env) (tick + front.length) entryAgrees (board.of_system entryStable) entryView
    obtain ⟨afterChild, middleSchedule, middleAgrees⟩ :=
      power.schedule env held midRights (tick + front.length + 1) enteredChild childAgrees
    obtain ⟨mReturn, childRun, afterView, powerStable⟩ :=
      middleSchedule.to_sail ⟨held, ram⟩ midRights
        (board.of_system (entryStable.trans linkStable)) childView
    obtain ⟨final, out, last, outView, tailStable, outAgrees⟩ :=
      schedule_segment (env := env) (tail_access powered) tail tailPermissions
        (tick + front.length + 1 + middle.length) middleAgrees tail_valid tail_decode
        (board.of_system ((entryStable.trans linkStable).trans powerStable)) afterView
    exact ⟨final, out, ⟨⟨front, middle, back, mEntry, mPower, mReturn, afterEntry, enteredChild,
      afterChild, rfl, first, link, enteredEq, childRun, last⟩⟩, outView,
      ((entryStable.trans linkStable).trans powerStable).trans tailStable, outAgrees⟩

end Crypto.BlsG1Affine.RISCV64
