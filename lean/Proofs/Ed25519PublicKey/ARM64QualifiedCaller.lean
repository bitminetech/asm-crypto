import Proofs.Ed25519PublicKey.ARM64QualifiedSchedule

namespace Crypto.Ed25519.PublicKey.ARM64.Qualified

set_option maxRecDepth 16000
set_option maxHeartbeats 2200000

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp12Mul.ARM64 (view view_scoped code_view restrict_byte_write restore_linked_path)
open Crypto.Ed25519.PointMul.ARM64 (viewProjection)
open Crypto.HMACSHA256 (stackRegion_slice)

private theorem entryBinding (base : Word) :
    (program base).base = base ∧ (program base).code.length = 112 := by
  refine ⟨rfl, ?_⟩
  change (program 0#64).code.length = 112
  decide +kernel

private theorem entryFits {base : Word} {m : Arm64.Memory} (loaded : (program base).CodeLoaded m) :
    (entryRegion base).Valid := by
  have h := (codeLoaded_iff.mp loaded).2.1
  rw [(entryBinding base).1, (entryBinding base).2] at h
  exact h

theorem wrapperView {profile base root s} (loaded : (program base).CodeLoaded s.mem) :
    (program base).CodeLoaded (view (scope profile base root) s).mem := by
  apply code_view loaded
  intro i small
  rw [(entryBinding base).1]
  exact .inl (.inl (caller_region_contains_offset _ (entryFits loaded) i (by rw [(entryBinding base).2] at small; exact small)))

theorem scheduleWrapper {profile base root s} {small events tick}
    (run : LinkedExecution (rootImage base) (view (scope profile base root) s) events small)
    (env : BorrowEnvironment (scope profile base root) (fun _ => True)) :
    ∃ out, Scheduled env tick s events out ∧ CPUProjection small = CPUProjection out ∧
      (∀ p, (scope profile base root).protected p → ¬(scope profile base root).exclusive p →
        out.mem.cells p = s.mem.cells p) ∧
      ∀ event ∈ events, CallAccess (scope profile base root) (observedAccessEvent event) := by
  let sc := scope profile base root
  have owned := run.borrowed_accesses (view_scoped sc s.mem)
  obtain ⟨serial, path, endpoint, unchanged⟩ := restore_linked_path run s rfl
  obtain ⟨actual, native, cpu, _⟩ := path.scheduled_owned env owned tick s rfl (fun _ _ => rfl)
  have projection : CPUProjection small = CPUProjection actual := by
    rw [endpoint, viewProjection, cpu]
  have scheduled := Scheduled.ofWrapper native
  exact ⟨actual, scheduled, projection, fun p held touch => scheduled.keepsCells p held
    (fun event seen hit => touch (owned event seen |>.2.1 p hit)), owned⟩

private theorem openingView {profile base s} (layout : Layout profile base s) (entry : Opening base s) :
    Opening base (view (scope profile base s) s) := by
  refine ⟨entry.entry, entry.alive, wrapperView entry.text, entry.aligned, entry.frameAligned, ?_⟩
  intro i
  apply caller_write_of_bytes
  intro j small
  apply restrict_byte_write
  · apply Or.inl
    have offset : 1408 + (8 * i.val + j) < 1504 := by have := i.isLt; omega
    have point := caller_region_contains_offset (frame s) layout.frameValid _ offset
    have saved : (frame s).base + BitVec.ofNat 64 1408 = s.sp - 96#64 :=
      congrArg Region.base (stackRegion_slice s.sp 1504 1408 96 (by decide))
    simpa only [BitVec.ofNat_add, ← BitVec.add_assoc, saved] using point
  · have write := entry.write i
    have granted := (allPerm_true_iff s.mem (fun p => p.w && !p.x)
      (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8).mp write j small
    apply (allPerm_true_iff s.mem (fun p => p.w && !p.x) _ 1).mpr
    intro k within
    have zero : k = 0 := by omega
    subst k
    simpa using granted

private theorem expandABI_transfer {base : Word} {s out small smallOut : State}
    (abi : ExpandEntryABI base small smallOut)
    (initial : CPUProjection small = CPUProjection s)
    (final : CPUProjection smallOut = CPUProjection out) :
    ExpandEntryABI base s out := by
  have reg (r : Reg) : out.readReg64 r = smallOut.readReg64 r := by
    rw [← projection_read64 out, ← final, projection_read64]
  have input (r : Reg) : small.readReg64 r = s.readReg64 r := by
    rw [← projection_read64 small, initial, projection_read64]
  have sp : small.sp = s.sp :=
    show (CPUProjection small).sp = (CPUProjection s).sp from congrArg State.sp initial
  exact ⟨(congrArg State.pc final).symm.trans abi.pc,
    (reg .lr).trans abi.link, (congrArg State.status final).symm.trans abi.alive,
    (congrArg State.sp final).symm.trans (abi.sp.trans (by rw [sp])),
    (reg .x0).trans (abi.seed.trans (input .x0)),
    (reg .x1).trans (abi.expanded.trans (by rw [sp])),
    (reg .x19).trans (abi.savedOutput.trans (input .x1))⟩

attribute [local irreducible] expandEntry

theorem scheduledOpening {profile base s} (layout : Layout profile base s) (entry : Opening base s)
    (env : BorrowEnvironment (scope profile base s) (fun _ => True)) :
    ∃ out events, Scheduled env 0 s events out ∧ ExpandEntryABI base s out ∧
      (∀ p, (scope profile base s).shared p → out.mem.cells p = s.mem.cells p) ∧
      ∀ event ∈ events, CallAccess (scope profile base s) (observedAccessEvent event) := by
  let small := view (scope profile base s) s
  have ready := openingView layout entry
  obtain ⟨events, native⟩ := opening_trace ready
  obtain ⟨out, scheduled, cpu, unchanged, owned⟩ := scheduleWrapper (tick := 0) native env
  have transferred := expandABI_transfer (opening_binds_expand ready)
    (viewProjection (scope profile base s)) cpu
  exact ⟨out, events, scheduled, transferred,
    fun p h => unchanged p (.inl h) (layout.sharedSeparate p h), owned⟩

end Crypto.Ed25519.PublicKey.ARM64.Qualified
