import Proofs.Ed25519PublicKey.ARM64QualifiedSchedule

namespace Crypto.Ed25519.PublicKey.ARM64.Qualified

set_option maxRecDepth 16000
set_option maxHeartbeats 2200000

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp12Mul.ARM64 (view view_scoped code_view restrict_byte_write restore_linked_path)
open Crypto.Ed25519.PointMul.ARM64 (viewProjection)
open Crypto.HMACSHA256 (stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (frameMem read64_eq_of_cells writeWords_word savedRegister)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)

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
      (∀ p, (scope profile base root).protected p → small.mem.read8 p = out.mem.read8 p) ∧
      (∀ p, (scope profile base root).protected p → ¬(scope profile base root).exclusive p →
        out.mem.cells p = s.mem.cells p) ∧
      ∀ event ∈ events, CallAccess (scope profile base root) (observedAccessEvent event) := by
  let sc := scope profile base root
  have owned := run.borrowed_accesses (view_scoped sc s.mem)
  obtain ⟨serial, path, endpoint, unchanged⟩ := restore_linked_path run s rfl
  obtain ⟨actual, native, cpu, cells⟩ := path.scheduled_owned env owned tick s rfl (fun _ _ => rfl)
  have projection : CPUProjection small = CPUProjection actual := by
    rw [endpoint, viewProjection, cpu]
  have scheduled := Scheduled.ofWrapper native
  refine ⟨actual, scheduled, projection, ?_, fun p held touch => scheduled.keepsCells p held
    (fun event seen hit => touch (owned event seen |>.2.1 p hit)), owned⟩
  intro p held
  rw [endpoint]
  exact (Crypto.BlsFp6Mul.RISCV64.restricted_read8 sc serial.mem p).trans (read8_of_cell _ (cells p held))

theorem openingView {profile base s} (layout : Layout profile base s) (entry : Opening base s) :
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

def savedSlot (s : State) : Region := Crypto.HMACSHA256.regionSlice (frame s) 1408 96

theorem savedSlot_member {profile base s} (layout : Layout profile base s) (i : Fin 12) (j : Fin 8) :
    (savedSlot s).Contains (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
  have bound : 8 * i.val + j.val < 96 := by have := i.isLt; have := j.isLt; omega
  have valid : (savedSlot s).Valid :=
    Crypto.HMACSHA256.regionSlice_valid _ _ _ layout.frameValid (by change _ ≤ 1504; decide)
  have start : (savedSlot s).base = s.sp - 96#64 :=
    congrArg Region.base (stackRegion_slice s.sp 1504 1408 96 (by decide))
  simpa only [BitVec.ofNat_add, ← BitVec.add_assoc, start] using
    caller_region_contains_offset (savedSlot s) valid (8 * i.val + j.val) bound

theorem read64_eq_of_octets {a b : Arm64.Memory} (p : Word)
    (same : ∀ j : Fin 8, a.read8 (p + BitVec.ofNat 64 j.val) =
      b.read8 (p + BitVec.ofNat 64 j.val)) : a.read64 p = b.read64 p := by
  simp only [Arm64.Memory.read64]
  rw [same ⟨0, by decide⟩, same ⟨1, by decide⟩, same ⟨2, by decide⟩, same ⟨3, by decide⟩,
      same ⟨4, by decide⟩, same ⟨5, by decide⟩, same ⟨6, by decide⟩, same ⟨7, by decide⟩]

private theorem expansion_saved {base : Word} {s : State} (opening : Opening base s) :
    (expandEntry s).mem = frameMem s 96#64 := by
  let saved := runDecoded save s
  let setup := runDecoded expandSetup saved
  have head : saved = _ :=
    Crypto.Poly1305.ARM64.enter_caller s 192#12 opening.aligned opening.frameAligned opening.write
  have savedMemory : saved.mem = frameMem s 96#64 := congrArg State.mem head
  have setupMemory : setup.mem = saved.mem := (expandSetup_effect saved).2.2.2.2
  unfold expandEntry
  exact (linkedBranch_effect setup _).memory.trans (setupMemory.trans savedMemory)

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
    ∃ out events, Scheduled env 0 s events out ∧ ExpandEntryABI base s out ∧ events.length = 12 ∧
      (∀ p, (scope profile base s).shared p → out.mem.cells p = s.mem.cells p) ∧
      (∀ i : Fin 12, out.mem.read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
        s.readReg64 (savedRegister i.val)) ∧
      (∀ event ∈ events, CallAccess (scope profile base s) (observedAccessEvent event)) ∧
      events = openingEvents (view (scope profile base s) s) := by
  let small := view (scope profile base s) s
  have ready := openingView layout entry
  obtain ⟨native, length⟩ := opening_trace ready
  obtain ⟨out, scheduled, cpu, values, unchanged, owned⟩ := scheduleWrapper (tick := 0) native env
  have transferred := expandABI_transfer (opening_binds_expand ready)
    (viewProjection (scope profile base s)) cpu
  refine ⟨out, openingEvents small, scheduled, transferred, length,
    fun p h => unchanged p (.inl h) (layout.sharedSeparate p h), ?_, owned, rfl⟩
  intro i
  let slot := s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)
  have linked : out.mem.read64 slot = (expandEntry small).mem.read64 slot := by
    apply read64_eq_of_octets
    intro j
    exact (values _ (.inr (.inl (sliceInside layout (by decide : 1408 + 96 ≤ 1504) _
      (savedSlot_member layout i j))))).symm
  rw [linked, expansion_saved ready]
  exact (writeWords_word small.mem (s.sp - 96#64) (fun i => small.readReg64 (savedRegister i))
    12 i.val i.isLt (by decide)).trans (Crypto.BlsFp12Mul.ARM64.view_reg _ _ _)

end Crypto.Ed25519.PublicKey.ARM64.Qualified
