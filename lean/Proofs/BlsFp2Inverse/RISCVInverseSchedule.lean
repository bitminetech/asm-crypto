import Proofs.BlsFpInverse.RISCVStandardEqual
import Proofs.BlsFpInverse.RISCVStandardSchedule

namespace Crypto.BlsFpInverse.RISCV64.Standard

open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (Addr CPU Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64 (decodeChunk)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.ARM64.Imported (caller_region_contains_offset)

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

/-- Actual retiring operations, including the inner indirect call and exponentiation. -/
def EnclosingSail {authority : BorrowScope} (env : MemorySchedule authority.protected)
    (base : Addr) (tick : Nat) (machine : Machine) (current : CPU)
    (events : List (List Access)) (final : Machine) (out : CPU) : Prop :=
  ∃ front middle back mEntry mPower mReturn afterEntry enteredChild afterChild,
    events = front ++ (callEvents base ++ (middle ++ back)) ∧
    Crypto.BlsFpPow.RISCV64.Standard.ProductSail env tick machine current front mEntry afterEntry ∧
    stepScalar.run (resumeRAM mEntry (env.advance (tick + front.length) afterEntry)) =
      .ok (some linkInstruction) mPower ∧
    enteredChild = linkStep (afterEntry.write (env.advance (tick + front.length) afterEntry)) ∧
    Crypto.BlsFpPow.RISCV64.Standard.SailPath env (tick + front.length + 1)
      mPower enteredChild middle mReturn afterChild ∧
    Crypto.BlsFpPow.RISCV64.Standard.ProductSail env (tick + front.length + 1 + middle.length)
      mReturn afterChild back final out

theorem native_serial {base : Addr} {c : Invocation base} {events : List (List Access)} {out : CPU}
    (native : Native c events out) : SerialResult c out := by
  cases native with | call _ _ facts _ => exact serial_result facts

private theorem core_preserves_access {bytes : List (Array UInt8)} {base : Addr}
    {s t : CPU} {ops : List Crypto.Poly1305.RISCV64.Op} {trace : List (List Access)}
    (path : Crypto.Poly1305.RISCV64.Replay bytes base s ops trace t) (a : Access)
    (grant : a.permitted s.mem = true) : a.permitted t.mem = true := by
  induction path with
  | nil => exact grant
  | step _ _ _ ih => exact ih (Crypto.AES128CTR.RISCV64.Op.permitted_after (.core _) _ a grant)

private theorem power_op_preserves_access (op : Crypto.BlsFpPow.RISCV64.Op) (s : CPU)
    (a : Access) (grant : a.permitted s.mem = true) : a.permitted (op.step s).mem = true := by
  cases op with
  | core i => exact Crypto.AES128CTR.RISCV64.Op.permitted_after (.core i) s a grant
  | shiftNibble => exact grant
  | branchSigned direction disp =>
    have eq : ((Crypto.BlsFpPow.RISCV64.Op.branchSigned direction disp).step s).mem = s.mem := by
      change (if branchTaken (Crypto.BlsFpPow.RISCV64.Op.branchCode direction) (s.reg 19) (s.reg 0)
        then {s with pc := s.pc + disp.signExtend 64} else s.advance 4).mem = s.mem
      split <;> rfl
    rw [eq]
    exact grant

private theorem power_wrapper_preserves_access {base : Addr} {s t : CPU} {trace : List (List Access)}
    (path : Crypto.BlsFpPow.RISCV64.Standard.Serial base s trace t) (a : Access)
    (grant : a.permitted s.mem = true) : a.permitted t.mem = true := by
  induction path with
  | nil => exact grant
  | @step s out op off tail decoded pc loaded placement ops rest ih =>
    exact ih (power_op_preserves_access op s a grant)


private theorem power_preserves_access {base : Addr} {s t : CPU} {trace : List (List Access)}
    (path : Crypto.BlsFpPow.RISCV64.Standard.Native base s trace t) (a : Access)
    (grant : a.permitted s.mem = true) : a.permitted t.mem = true := by
  induction path with
  | done => exact grant
  | wrapper front _ ih => exact ih (power_wrapper_preserves_access front a grant)
  | product _ _ front _ ih => exact ih (core_preserves_access front a grant)

theorem native_preserves_access {base : Addr} {c : Invocation base}
    {events : List (List Access)} {out : CPU} (native : Native c events out)
    (a : Access) (grant : a.permitted c.cpu.mem = true) : a.permitted out.mem = true := by
  cases native with
  | call prologue power _ tail =>
    have before := core_preserves_access prologue a grant
    rw [← power_memory] at before
    exact core_preserves_access tail a (power_preserves_access power a before)

theorem native_permissions {base : Addr} {c : Invocation base}
    {events : List (List Access)} {out : CPU} (native : Native c events out) (p : Addr) :
    out.mem.perm p = c.cpu.mem.perm p := by
  cases native with
  | call _ _ powered tail =>
    exact (Crypto.BlsFpPow.RISCV64.Standard.Replay.keeps_perm tail p).trans (powered.permission p)

theorem native_borrowed_enclosing {base : Addr} {c : Invocation base} {authority : BorrowScope}
    (included : ∀ p, (scope base c.cpu).protected p → authority.protected p)
    (permissions : ScopedPermissions authority c.cpu.mem) {events : List (List Access)} {out : CPU}
    (native : Native c events out) : ∀ e ∈ events, ∀ a ∈ e, CallAccess authority (memoryEvent a) := by
  cases native with
  | @call u front middle back prologue power powered tail =>
    have left := prologue.borrowed_accesses permissions
    have mid := power.borrowed (permissions.preserved (prelude_permissions c.cpu))
    have right := tail.borrowed_accesses (permissions.preserved powered.permission)
    intro e observed a member
    simp only [List.mem_append] at observed
    rcases observed with h | h | h | h
    · exact left e h a member
    · obtain rfl := List.mem_singleton.mp h
      obtain rfl := List.mem_singleton.mp member
      refine ⟨?_, by simp [memoryEvent], by simp [memoryEvent], by simp [memoryEvent]⟩
      intro p used
      change ∃ i < 4, p = (base + 46#64) + BitVec.ofNat 64 i at used
      obtain ⟨i, fits, rfl⟩ := used
      rw [BitVec.add_assoc, ← show BitVec.ofNat 64 46 = 46#64 from rfl, ← BitVec.ofNat_add]
      exact included _ (.inl (.inl (caller_region_contains_offset (inverseArea base)
        c.inversePlacement.window.noWrap _ (by change 46 + i < 84; omega))))
    · exact mid e h a member
    · exact right e h a member

theorem held_power_enclosing {base : Addr} (c : Invocation base) {authority : BorrowScope}
    (included : ∀ p, (scope base c.cpu).protected p → authority.protected p) :
    Crypto.BlsFpPow.RISCV64.Standard.CodeHeld (powAt base) authority.protected := by
  constructor
  · intro i fits
    exact included _ (.inl (.inr (.inl
      (caller_region_contains_offset (powerArea base) c.powerPlacement.window.noWrap i fits))))
  · intro i fits
    exact included _ (.inl (.inr (.inr (.inl
      (caller_region_contains_offset (productArea base) c.productPlacement.window.noWrap i fits)))))

theorem enclosing_sail {base : Addr} (c : Invocation base) {authority : BorrowScope}
    (included : ∀ p, (scope base c.cpu).protected p → authority.protected p)
    (permissions : ScopedPermissions authority c.cpu.mem)
    {trace : List (List Access)} {serial : CPU} (native : Native c trace serial)
    (env : MemorySchedule authority.protected) (tick : Nat) {s : CPU}
    (agree : BorrowAgreement authority.protected c.cpu s)
    (ram : ∀ p, authority.protected p → RAMWindow p 1)
    {machine : Machine} (board : ScalarBoard machine) (view : StateAgrees machine s) :
    ∃ final out, EnclosingSail env base tick machine s trace final out ∧ StateAgrees final out ∧
      SystemRegistersAgree machine final ∧ BorrowAgreement authority.protected serial out := by
  cases native with
  | @call u front middle back prologue power powered tail =>
    have childPerm := permissions.preserved (prelude_permissions c.cpu)
    have midRights := power.borrowed childPerm
    have tailPerm := permissions.preserved powered.permission
    have held := held_power_enclosing c included
    obtain ⟨mEntry, afterEntry, first, entryView, entryStable, entryAgrees⟩ :=
      schedule_segment (env := env) (prelude_access c) prologue permissions tick
        agree prelude_valid prelude_decode board view
    obtain ⟨mPower, enteredChild, link, enteredEq, childView, linkStable, childAgrees⟩ :=
      schedule_link_enclosing c included (env := env) (tick + front.length) entryAgrees
        (board.of_system entryStable) entryView
    obtain ⟨afterChild, work, middleAgrees⟩ :=
      power.schedule env held midRights (tick + front.length + 1) enteredChild childAgrees
    obtain ⟨mReturn, retired, afterView, powerStable⟩ :=
      work.to_sail ⟨held, ram⟩ midRights (board.of_system (entryStable.trans linkStable)) childView
    obtain ⟨final, out, last, outView, tailStable, outAgrees⟩ :=
      schedule_segment (env := env) (tail_access powered) tail tailPerm (tick + front.length + 1 + middle.length)
        middleAgrees tail_valid tail_decode (board.of_system ((entryStable.trans linkStable).trans powerStable)) afterView
    exact ⟨final, out, ⟨front, middle, back, mEntry, mPower, mReturn, afterEntry, enteredChild, afterChild,
      rfl, first, link, enteredEq, retired, last⟩, outView,
      ((entryStable.trans linkStable).trans powerStable).trans tailStable, outAgrees⟩

end Crypto.BlsFpInverse.RISCV64.Standard
