import Proofs.BlsG2Decode.X86Prefix
import Proofs.BlsG2Decode.Canonical
import Proofs.BlsG2Decode.PointFrame

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG2Decode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView platformState)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG2InSubgroup.X86_64 (Included)
open Crypto.BlsG2Uncompress.X86_64 (callerInput callerLink linkedCode linkedLiteral callerScope)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

open Crypto.BlsG2InSubgroup (Site)
open Crypto.BlsG2InSubgroup.X86_64 (target atIndex instructions image subgroupStatic Tables
  Resources scopeAt loc slot flagRegion)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)
open Crypto.BlsG2Double (readPoint)
open Crypto.BlsFp12Conjugate (slice_valid slices_disjoint)

structure PredicateTables [FeatureProfile] (addr : Val) (rights : Authority) (s : Cpu) : Prop where
  targets : ∀ k, canonical (target addr k) = true
  links : ∀ n : Site, canonical (atIndex addr (n.val + 1)) = true
  code : loaded instructions addr s
  valid : (image addr).Valid
  executeCode : ∀ i < byteLength instructions,
    canonical (addr + BitVec.ofNat 64 i) = true ∧ rights.executable (addr + BitVec.ofNat 64 i)
  tables : ∀ k (t : Cpu), t.rip = target addr k →
    (∀ p, subgroupStatic (target addr k) t p k → t.mem.read p = s.mem.read p) →
    Tables (target addr k) t rights k

structure ResourcesAt (adx : Bool) (base : Val) (rights : Authority) (s : Cpu) : Prop where
  boundary : Boundary adx base rights s
  parser : ParserStatic adx base rights s
  link : canonical (CallSite.subgroup.link base) = true
  tables : @PredicateTables ⟨adx⟩ (subgroupBase base) rights s

variable {adx : Bool} {base : Val} {rights : Authority} {s prior u : Cpu}
  {point : BlsG2Neg.Point} {es fs : List Event}

theorem point_after_subgroup_entry (res : WrapperResources adx base rights s)
    (entry : SubgroupEntered base s prior u)
    (stored : readPoint (byteView prior.mem) (pointSlot s).base = point) :
    readPoint (byteView u.mem) (u.regs.get .rdi) = point := by
  rw [entry.point, ← stored]
  have valid : (pointSlot s).Valid := by
    rw [point_slice]
    exact slice_valid _ _ _ res.extent (by change _ ≤ 3984; decide) (by decide)
  apply point_frame valid
  intro p hit
  change (pointSlot s).Contains p at hit
  simp only [byteView, Arm64.Memory.ofFn]
  rw [entry.memory]
  congr 2
  apply childLink_frame res
  intro link
  exact slices_disjoint _ 3608 8 3616 288 res.extent (by decide)
    (by change _ ≤ 3984; decide) (by decide) (by decide) p ⟨link, point_slice s ▸ hit⟩

def subgroup_invocation (res : ResourcesAt adx base rights s)
    (parsed : Parsed adx base rights s prior es)
    (call : LinkedReplay (wrapperFamily adx base) rights prior fs u)
    (entry : SubgroupEntered base s prior u)
    (accepted : BlsG2Uncompress.reference (callerEncoded s) = some point) :
    @Resources ⟨adx⟩ (subgroupBase base) := by
  letI : FeatureProfile := ⟨adx⟩
  have b := res.boundary
  have frame := b.wrapper
  have valid := writable_valid frame.extent
  have split := subgroup_disjoint entry valid
  have space := child_address b entry.stack
  have even : (s.regs.get .rsp).toNat % 8 = 0 := by have := b.aligned; omega
  have code (p : Val) (hit : predicateBytes adx (subgroupBase base) p) :
      (scope adx base s).shared p := .inr (.inr (.inr (.inr (.inr hit))))
  have preserved (p : Val) (hit : predicateBytes adx (subgroupBase base) p) :
      u.mem.read p = s.mem.read p :=
    (call.keeps_unwritable p (b.readonly p (code p hit))).trans (parsed.shared p (code p hit))
  have read (p : Val) (hit : (workStack s).Contains p) : canonical p = true ∧ rights.readable p :=
    frame.read p ⟨hit.1, Nat.lt_of_lt_of_le hit.2 (Nat.add_le_add_left (by decide : 3976 ≤ 3984) _)⟩
  have pred p (hit : (predicateStack u).Contains p) : (workStack s).Contains p :=
    Core.x86.inside _ valid .predicate p (subgroup_stack entry ▸ hit)
  have stored := point_after_subgroup_entry frame entry (parsed.point _ accepted)
  refine {
    cpu := u, authority := rights, pc := entry.pc, live := entry.live, aligned := space.2
    layout := subgroup_layout entry even frame.space, available := space.1
    flagValid := by rw [subgroup_flag entry]; exact Core.x86.slot_valid _ valid .flag
    flagAligned := ?_, flagApart := split.1, inStack := subgroup_inside entry valid
    childApart := subgroup_child_apart entry valid, linkApart := subgroup_link_apart entry valid
    savedApart := subgroup_saved_apart entry valid
    linkValid := by rw [subgroup_link_slot entry]; exact Core.x86.slot_valid _ valid .link
    returnCanonical := by rw [BlsG2InSubgroup.X86_64.link, subgroup_link entry]; exact res.link
    targets := res.tables.targets, links := res.tables.links
    code := ?_, codeValid := res.tables.valid, executeCode := res.tables.executeCode
    separate := ?_, tables := ?_, reads := ?_, readStack := fun p hit => read p (pred p hit)
    readLink := ?_, writes := fun p held => frame.write p (predicate_exclusive (adx := adx) entry valid p held)
    canonicalInput := parser_canonical accepted stored }
  · change (flagRegion u).base.toNat % 8 = 0
    rw [subgroup_flag entry]
    exact Geometry.aligned .x86 _ even frame.space 3904 (by decide) (by decide)
  · intro j fit
    change UInt8.ofBitVec (u.mem.read (subgroupBase base + BitVec.ofNat 64 j)) = _
    rw [preserved (subgroupBase base + BitVec.ofNat 64 j)
      (.inl (caller_region_contains_offset _ res.tables.valid j fit))]
    exact res.tables.code j fit
  · intro p owned shared
    have work := predicate_exclusive (adx := adx) entry valid p owned
    rcases shared with ins | tables | link | input
    · exact b.separate p (.inl work) (code p (.inl ins))
    · exact b.separate p (.inl work) (code p (.inr tables))
    · rw [subgroup_link_slot entry] at link
      rcases owned with stack | flag
      · exact Core.x86.separate _ valid .predicate .link (by decide) p
          ⟨subgroup_stack entry ▸ (show (predicateStack u).Contains p from stack), link⟩
      · exact Core.x86.separate _ valid .link .flag (by decide) p ⟨link, subgroup_flag entry ▸ flag⟩
    · exact owned.elim (fun w => split.2.1 p ⟨w, input⟩) (fun f => split.2.2 p ⟨input, f⟩)
  · intro k t pc same
    apply res.tables.tables k t pc
    exact fun p hit => (same p hit).trans (preserved p (.inr ⟨k, t, pc, hit⟩))
  · intro i p hit
    apply read p
    by_cases localSlot : i = .input
    · subst i
      rw [subgroup_point entry] at hit
      exact Core.x86.inside _ valid .point p hit
    · exact pred p (subgroup_inside entry valid i localSlot p hit)
  · intro p hit
    rw [subgroup_link_slot entry] at hit
    exact read p (Core.x86.inside _ valid .link p hit)

#print axioms subgroup_invocation
#print axioms point_after_subgroup_entry

end Crypto.BlsG2Decode.X86_64
