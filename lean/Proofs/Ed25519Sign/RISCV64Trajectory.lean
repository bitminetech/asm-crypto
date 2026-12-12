import Proofs.Ed25519Sign.RISCV64Placement
import Proofs.Ed25519PublicKey.RISCV64QualifiedSchedule
import Proofs.Ed25519Hash.RISCV64ChildRegisterFrame

namespace Crypto.Ed25519.Sign.RISCV64

open Crypto.RISCV64 (CPU Addr Access memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.Baseline
open Crypto.Ed25519.FePow.RISCV64 (ByteArea restore_trace)
open Crypto.Ed25519.PublicKey.RISCV64 (observePolyCode)
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Environment Run)
open Crypto.BlsFpSqrt.ARM64.Restricted
  (view restrictMem restricted_scope restricted_read8 restricted_exec restricted_read restricted_write)
open Crypto.BlsFpSqrt.RISCV64.ViewOps (view_mem view_register view_pc step_view accesses_view)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)

structure LocalInput (root current : CPU) (base : Addr) (scope : BorrowScope) : Prop where
  layout : RAMWindow base extent
  bytes : loaded (image ++ [fetchSuffix]) base current
  executable : current.mem.canExec base extent = true
  codeOwned : ∀ p, (⟨base, extent⟩ : Region).Contains p → scope.protected p
  stack : ByteArea current (frameBase root) 1952
  frameOwned : ∀ p, (⟨frameBase root, 1952⟩ : Region).Contains p → scope.exclusive p
  signature : ByteArea current (root.reg 12#5) 64
  signatureOwned : ∀ p, (⟨root.reg 12#5, 64⟩ : Region).Contains p → scope.exclusive p

private theorem clipArea {s : CPU} {base : Addr} {size : Nat} {scope : BorrowScope}
    (area : ByteArea s base size) (owns : ∀ p, (⟨base, size⟩ : Region).Contains p → scope.exclusive p) :
    ByteArea (view scope s) base size := by
  refine ⟨area.ram, area.aligned, ?_, ?_⟩
  · intro i fit
    rw [view_mem, restricted_read (fun j hj => by
      have zero : j = 0 := by omega
      subst j
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact .inr (owns _ (caller_region_contains_offset (⟨base, size⟩ : Region) area.ram.noWrap i fit)))]
    exact area.read i fit
  · intro i fit
    rw [view_mem, restricted_write (fun j hj => by
      have zero : j = 0 := by omega
      subst j
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact owns _ (caller_region_contains_offset (⟨base, size⟩ : Region) area.ram.noWrap i fit))]
    exact area.write i fit

private theorem executeView (scope : BorrowScope) (code : List Op) (s : CPU) :
    execute code (view scope s) = view scope (execute code s) := by
  induction code generalizing s with
  | nil => rfl
  | cons op tail ih =>
    change execute tail (op.step (view scope s)) = view scope (execute tail (op.step s))
    have project := step_view scope (.core op) s
    change op.step (view scope s) = view scope (op.step s) at project
    rw [project]
    exact ih _

private theorem observesView (scope : BorrowScope) (code : List Op) (s : CPU) :
    observePolyCode code (view scope s) = observePolyCode code s := by
  induction code generalizing s with
  | nil => rfl
  | cons op tail ih =>
    change op.accesses (view scope s) :: observePolyCode tail (op.step (view scope s)) =
      op.accesses s :: observePolyCode tail (op.step s)
    have access := accesses_view scope (.core op) s
    change op.accesses (view scope s) = op.accesses s at access
    have project := step_view scope (.core op) s
    change op.step (view scope s) = view scope (op.step s) at project
    rw [access, project, ih]

theorem segmentPlatform (seg : Segment) (s : CPU) (r : Crypto.RISCV64.Reg)
    (h : Crypto.Ed25519.Hash.RISCV64.PlatformRegister r) :
    (execute seg.code s).reg r = s.reg r := by
  cases seg with
  | call stage => cases stage <;>
      exact Crypto.Ed25519.Hash.RISCV64.static_register _ _ _ h (by decide +kernel) (by decide +kernel)
  | _ => exact Crypto.Ed25519.Hash.RISCV64.static_register _ _ _ h (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
theorem trajectory {base root current scope} {seg : Segment}
    (admit : LocalInput root current base scope)
    (pc : current.pc = base + BitVec.ofNat 64 (byteLength seg.leading)) (even : current.pc.toNat % 2 = 0)
    (saveStack : seg = .save → current.reg 2#5 = root.reg 2#5)
    (workingStack : seg = .restore ∨ seg = .copySignature → current.reg 2#5 = root.reg 2#5 - 592#64)
    (sig : seg = .copySignature → current.reg 9#5 = root.reg 12#5)
    (env : Environment scope) (tick : Nat) (m : Machine) (board : ScalarBoard m) (state : StateAgrees m current) :
    ∃ next out, Run env tick m current (observePolyCode seg.code current) next out ∧ StateAgrees next out ∧
      SystemRegistersAgree m next ∧
      (∀ e ∈ observePolyCode seg.code current, ∀ a ∈ e, CallAccess scope (memoryEvent a)) ∧
      out.pc = (execute seg.code current).pc ∧ out.regs = (execute seg.code current).regs ∧
      ∀ p, scope.protected p → out.mem.read8 p = (execute seg.code current).mem.read8 p := by
  let clipped := view scope current
  have text : loaded (image ++ [fetchSuffix]) base clipped := by
    intro i fit
    simpa only [clipped, view_mem, restricted_read8] using admit.bytes i fit
  have codeGrant : clipped.mem.canExec base extent = true := by
    rw [show clipped.mem = restrictMem scope current.mem from view_mem _ _,
      restricted_exec (scope := scope) (p := base) (n := extent) (fun i fit =>
        admit.codeOwned _ (caller_region_contains_offset (⟨base, extent⟩ : Region) admit.layout.noWrap i fit))]
    exact admit.executable
  have place : Placement seg base clipped := callerPlacement pc even text admit.layout codeGrant
    (clipArea admit.stack admit.frameOwned) (clipArea admit.signature admit.signatureOwned) saveStack workingStack sig
  have rights := restricted_scope scope current.mem
  have path := place.native rights
  obtain ⟨serial, original, related, _⟩ := restore_trace path current rfl
  rw [observesView scope seg.code current] at original
  obtain ⟨next, out, ran, relation, agrees, system⟩ :=
    original.schedule env.schedule tick current (Crypto.RISCV64.BorrowAgreement.refl _ _) m board state
  change execute seg.code (view scope current) = view scope serial at related
  rw [executeView] at related
  refine ⟨next, out, ran, relation, system, ?_, ?_, ?_, ?_⟩
  · intro e found a member
    apply path.accesses rights e _ a member
    simpa only [clipped, observesView] using found
  · exact agrees.pc.symm.trans (congrArg CPU.pc related).symm
  · exact agrees.registers.symm.trans (congrArg CPU.regs related).symm
  · intro p owned
    exact (read8_of_cell p (agrees.memory p owned)).symm.trans (by
      simpa only [view_mem, restricted_read8] using (congrArg (fun cpu : CPU => cpu.mem.read8 p) related).symm)

#print axioms trajectory
#print axioms segmentPlatform

end Crypto.Ed25519.Sign.RISCV64
