import Proofs.Ed25519PublicKey.RISCV64QualifiedCaller
import Proofs.Ed25519PublicKey.RISCV64QualifiedExpand
import Proofs.Ed25519FePow.RISCV64FreshFragments
import Proofs.Poly1305.RISCV64MacFinish

namespace Crypto.Ed25519.PublicKey.RISCV64.Qualified

open Crypto.RISCV64 (Access Addr CPU memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline
open Crypto.Poly1305.RISCV64
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)
open Crypto.HMACSHA256.RISCV64 (frameSlots FrameSlot permitted_access_borrow)
open Crypto.BlsFpSqrt.ARM64.Restricted (view restrictMem restricted_scope restricted_read8 restricted_exec)
open FePow.RISCV64 (ByteArea)
open Crypto.Keccak256 (byteLength)

theorem Run.frameArea {base root : _} {env : Environment (scope base root)} {tick m s events next out}
    (ran : Run env tick m s events next out) (area : ByteArea s (rootFrame root).base 1664) :
    ByteArea out (rootFrame root).base 1664 := by
  refine ⟨area.ram, area.aligned, ?_, ?_⟩
  · intro i bound
    exact ran.keepsReadable (.inr (.inl (caller_region_contains_offset _ area.ram.noWrap i bound))) (area.read i bound)
  · intro i bound
    have held := ran.keepsPermissions (.inr (.inl (caller_region_contains_offset _ area.ram.noWrap i bound)))
    simpa only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, BitVec.add_zero, Bool.and_true, held]
      using area.write i bound

theorem Run.text {base root : _} {env : Environment (scope base root)} {tick m s events next out}
    (ran : Run env tick m s events next out)
    (owner : ∀ e ∈ events, ∀ a ∈ e, CallAccess (scope base root) (memoryEvent a))
    (layout : Layout base root) {image addr bytes} (text : CallerText image addr bytes s)
    (inside : ∀ p, (⟨addr, bytes⟩ : Region).Contains p → (scope base root).shared p) :
    CallerText image addr bytes out := by
  refine ⟨?_, text.ram, ?_, text.length⟩
  · intro i fit
    have p := inside _ (caller_region_contains_offset (⟨addr, bytes⟩ : Region) text.ram.noWrap i (Nat.lt_of_lt_of_le fit text.length))
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (ran.keepsShared owner layout.sharedSeparate p))).trans (text.loaded i fit)
  · apply (Crypto.ARM64.Imported.allPerm_true_iff ..).mpr
    intro i fit
    have p := inside _ (caller_region_contains_offset (⟨addr, bytes⟩ : Region) text.ram.noWrap i fit)
    rw [ran.keepsPermissions (.inl p)]
    exact (Crypto.ARM64.Imported.allPerm_true_iff ..).mp text.exec i fit

private theorem spanData (s : CPU) (part : Part) :
    dataEvents part.code s =
      match part with
      | .save => frameSlots.map fun slot => .write (savedBase s + BitVec.ofNat 64 (8 * slot.index)) .double
      | .leave => frameSlots.map fun slot => .read (s.reg 2#5 + 192#64 + BitVec.ofNat 64 (8 * slot.index)) .double
      | _ => [] := by
  cases part
  case save =>
    change dataEvents (callerEnter 192) s = _
    rw [caller_enter_data]
    apply List.map_congr_left
    intro slot _
    simp only [savedOffset, BitVec.ofNat_add, ← BitVec.add_assoc]
    have position : reservedStack s 192 + BitVec.ofNat 64 192 = savedBase s := by
      unfold reservedStack savedBase
      change s.reg 2#5 - 304#64 + 192#64 = s.reg 2#5 - 112#64
      bv_omega
    rw [position]
  case leave =>
    let zero := (scalar (.addi 10 0 0#64) 2).step s
    have reg : zero.reg 2#5 = s.reg 2#5 := by
      simp (config := {decide := true}) [zero, Crypto.Poly1305.RISCV64.scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
        Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
        Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]
    change dataEvents (callerLeave 192) zero = _
    rw [caller_return_events]
    apply List.map_congr_left
    intro slot _
    simp only [frameSlotAddress, savedOffset, BitVec.ofNat_add, ← BitVec.add_assoc, reg]
  case expand => rfl
  case multiply => rfl
  case encode => rfl

private theorem slotFits (slot : FrameSlot) (seen : slot ∈ frameSlots) : slot.index < 13 :=
  of_decide_eq_true (List.all_eq_true.mp
    (show frameSlots.all (fun r => decide (r.index < 13)) = true by decide +kernel) slot seen)

theorem callerPlacement {base root current part} (text : CallerText entryImage base 96 current)
    (atPC : current.pc = base + BitVec.ofNat 64 (byteLength part.leading))
    (even : current.pc.toNat % 2 = 0)
    (saveStack : part = .save → current.reg 2#5 = root.reg 2#5)
    (leaveStack : part = .leave → current.reg 2#5 = root.reg 2#5 - 304#64)
    (stack : ByteArea current (rootFrame root).base 1664) : Placement part base current := by
  have region : ByteArea current (savedBase root) 104 := by
    have pos : savedBase root = (rootFrame root).base + BitVec.ofNat 64 1552 := by
      unfold savedBase rootFrame Crypto.HMACSHA256.stackRegion
      change root.reg 2#5 - 112#64 = root.reg 2#5 - 1664#64 + 1552#64
      bv_omega
    rw [pos]
    exact stack.slice 1552 104 (by decide) (by decide) (by decide)
  have grant (a : Access) (seen : a ∈ dataEvents part.code current) :
      a.permitted current.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    rw [spanData] at seen
    cases part
    case save =>
      obtain ⟨slot, member, rfl⟩ := List.mem_map.mp seen
      have size := slotFits slot member
      have pos : savedBase current = savedBase root := by unfold savedBase; rw [saveStack rfl]
      simp only [pos]
      exact region.writeWord (8 * slot.index) (by omega) (by omega)
    case leave =>
      obtain ⟨slot, member, rfl⟩ := List.mem_map.mp seen
      have size := slotFits slot member
      have pos : current.reg 2#5 + 192#64 = savedBase root := by
        rw [leaveStack rfl]
        unfold savedBase
        bv_omega
      simp only [pos]
      exact region.readWord (8 * slot.index) (by omega) (by omega)
    case expand => exact False.elim (List.not_mem_nil seen)
    case multiply => exact False.elim (List.not_mem_nil seen)
    case encode => exact False.elim (List.not_mem_nil seen)
  exact ⟨atPC, even, text.loaded, text.ram, text.exec, fun a h => (grant a h).1, fun a h => (grant a h).2⟩

open Crypto.BlsFpSqrt.ARM64.Restricted (restricted_read restricted_write)
open Crypto.BlsFpSqrt.RISCV64.ViewOps (view_mem view_register view_pc)

private theorem clipText {base root current} (text : CallerText entryImage base 96 current) :
    CallerText entryImage base 96 (view (scope base root) current) := by
  refine ⟨?_, text.ram, ?_, text.length⟩
  · intro i fit
    simpa only [view_mem, restricted_read8] using text.loaded i fit
  · rw [view_mem, restricted_exec (scope := scope base root) (p := base) (n := 96) (fun i hi => .inl (.inl (caller_region_contains_offset
      (wrapperRegion base) text.ram.noWrap i hi)))]
    exact text.exec

private theorem clipFrame {base root current} (frame : ByteArea current (rootFrame root).base 1664) :
    ByteArea (view (scope base root) current) (rootFrame root).base 1664 := by
  refine ⟨frame.ram, frame.aligned, ?_, ?_⟩
  · intro i fit
    rw [view_mem, restricted_read (fun j hj => by
      have zero : j = 0 := by omega
      subst j
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact .inr (.inl (caller_region_contains_offset (rootFrame root) frame.ram.noWrap i fit)))]
    exact frame.read i fit
  · intro i fit
    rw [view_mem, restricted_write (fun j hj => by
      have zero : j = 0 := by omega
      subst j
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact .inl (caller_region_contains_offset (rootFrame root) frame.ram.noWrap i fit))]
    exact frame.write i fit

private theorem executeView (sc : BorrowScope) (code : List Op) (s : CPU) :
    execute code (view sc s) = view sc (execute code s) := by
  induction code generalizing s with
  | nil => rfl
  | cons op tail ih =>
    change execute tail (op.step (view sc s)) = view sc (execute tail (op.step s))
    have projection := Crypto.BlsFpSqrt.RISCV64.ViewOps.step_view sc (.core op) s
    change op.step (view sc s) = view sc (op.step s) at projection
    rw [projection]
    exact ih _

private theorem observesView (sc : BorrowScope) (code : List Op) (s : CPU) :
    observePolyCode code (view sc s) = observePolyCode code s := by
  induction code generalizing s with
  | nil => rfl
  | cons op tail ih =>
    change op.accesses (view sc s) :: observePolyCode tail (op.step (view sc s)) =
      op.accesses s :: observePolyCode tail (op.step s)
    have observed := Crypto.BlsFpSqrt.RISCV64.ViewOps.accesses_view sc (.core op) s
    change op.accesses (view sc s) = op.accesses s at observed
    have projection := Crypto.BlsFpSqrt.RISCV64.ViewOps.step_view sc (.core op) s
    change op.step (view sc s) = view sc (op.step s) at projection
    rw [observed, projection, ih]

theorem wrapperTrajectory {base root current} {part : Part}
    (text : CallerText entryImage base 96 current)
    (atPC : current.pc = base + BitVec.ofNat 64 (byteLength part.leading))
    (even : current.pc.toNat % 2 = 0)
    (saveStack : part = .save → current.reg 2#5 = root.reg 2#5)
    (leaveStack : part = .leave → current.reg 2#5 = root.reg 2#5 - 304#64)
    (stack : ByteArea current (rootFrame root).base 1664)
    (env : Environment (scope base root)) (tick : Nat)
    (m : Machine) (board : ScalarBoard m) (state : StateAgrees m current) :
    ∃ next out, Run env tick m current (observePolyCode part.code current) next out ∧ StateAgrees next out ∧
      SystemRegistersAgree m next ∧
      (∀ e ∈ observePolyCode part.code current, ∀ a ∈ e, CallAccess (scope base root) (memoryEvent a)) ∧
      out.pc = (execute part.code current).pc ∧ out.regs = (execute part.code current).regs ∧
      ∀ p, (scope base root).protected p →
        out.mem.read8 p = (execute part.code current).mem.read8 p := by
  let sc := scope base root
  let clipped := view sc current
  have place : Placement part base clipped :=
    callerPlacement (clipText text) atPC even saveStack leaveStack (clipFrame stack)
  have rights := restricted_scope sc current.mem
  have path := place.native rights
  obtain ⟨serial, original, related, _⟩ := FePow.RISCV64.restore_trace path current rfl
  rw [observesView sc part.code current] at original
  obtain ⟨next, out, ran, relation, agrees, system⟩ :=
    original.schedule env.schedule tick current (Crypto.RISCV64.BorrowAgreement.refl _ _) m board state
  change execute part.code (view sc current) = view sc serial at related
  rw [executeView] at related
  refine ⟨next, out, ran, relation, system, ?_, ?_, ?_, ?_⟩
  · intro e found a member
    apply path.accesses rights e _ a member
    simpa only [clipped, observesView] using found
  · exact agrees.pc.symm.trans (congrArg CPU.pc related).symm
  · exact agrees.registers.symm.trans (congrArg CPU.regs related).symm
  · intro p held
    have val := (read8_of_cell p (agrees.memory p held)).symm
    exact val.trans (by simpa only [view_mem, restricted_read8] using
      (congrArg (fun cpu : CPU => cpu.mem.read8 p) related).symm)

end Crypto.Ed25519.PublicKey.RISCV64.Qualified
