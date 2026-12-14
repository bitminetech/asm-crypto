import Proofs.HKDFSHA256.X86ExpandPreflight
import Proofs.HMACSHA256.X86KeyResources

namespace Crypto.HKDFSHA256.X86_64

open X86 Crypto.X86_64 Crypto.Reference Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint frame_base_end)
open Crypto.HMACSHA256.X86_64 (routineAddress key finish shaAddress keyImage ReadWord WriteWord LinkedExecution)

set_option maxRecDepth 8192

theorem ExpandLocalCall.stack_inside {base au s b prk info len} (c : ExpandLocalCall base au s b prk info len extra textRegion)
    (off size : Nat) (fits : off + size ≤ (extra + 168)) {p : Val} (on : (regionSlice b.stack off size).Contains p) :
    b.stack.Contains p :=
  regionSlice_inside _ _ _ c.valid.stack (c.stack_bytes.symm ▸ fits) p on

theorem ExpandLocalCall.slice_valid {base au s b prk info len} (c : ExpandLocalCall base au s b prk info len extra textRegion)
    (off size : Nat) (fits : off + size ≤ (extra + 168)) : (regionSlice b.stack off size).Valid :=
  regionSlice_valid _ _ _ c.valid.stack (c.stack_bytes.symm ▸ fits)

theorem ExpandLocalCall.stack_canonical {base au s b prk info len} (c : ExpandLocalCall base au s b prk info len extra textRegion)
    {p : Val} (on : b.stack.Contains p) : canonical p = true :=
  c.canonicalBuffers p (.inr (.inr (.inr on)))

theorem ExpandLocalCall.writable_slice {base au s b prk info len} (c : ExpandLocalCall base au s b prk info len extra textRegion)
    (off size : Nat) (fits : off + size ≤ (extra + 160)) {p : Val} (on : (regionSlice b.stack off size).Contains p) :
    au.writable p := by
  apply c.writableStack p (c.stack_inside off size (by first | decide | omega) on)
  rw [c.return_slice]
  intro hit
  exact regionSlices_disjoint _ _ _ (extra + 160) 8 c.valid.stack fits (c.stack_bytes.symm ▸ le_refl (extra + 168)) p ⟨on, hit⟩

theorem ExpandLocalCall.local_below {base au s b prk info len} (c : ExpandLocalCall base au s b prk info len 696 textRegion) :
    704 ≤ (localStack s).toNat := by
  have e := frame_base_end (s.regs.get .rsp) 152
    (Nat.le_trans (by decide : 152 ≤ 856) c.stackAvailable)
  change (localStack s).toNat + 152 = (s.regs.get .rsp).toNat at e
  have available := c.stackAvailable
  omega

theorem ExpandLocalCall.local_aligned {base au s b prk info len} (c : ExpandLocalCall base au s b prk info len extra textRegion) :
    (localStack s).toNat % 16 = 0 := by
  have e := frame_base_end (s.regs.get .rsp) 152
    (Nat.le_trans (by omega : 152 ≤ (extra + 160)) c.stackAvailable)
  change (localStack s).toNat + 152 = (s.regs.get .rsp).toNat at e
  have h := c.stackAligned
  omega

theorem ExpandLocalCall.call_slot {base au s b prk info len} (c : ExpandLocalCall base au s b prk info len extra textRegion) :
    regionSlice b.stack (extra + 0) 8 = ⟨localStack s - 8#64, 8⟩ := by
  rw [(c.top_slice 0 8 (by decide))]
  simp only [localStack, BitVec.sub_sub]
  rfl

theorem ExpandLocalCall.call_push {base au s b prk info len} (c : ExpandLocalCall base au s b prk info len extra textRegion) :
    WriteWord au (localStack s - 8#64) := by
  intro j hj
  have on := caller_region_contains_offset _ (c.slice_valid (extra + 0) 8 (by first | decide | omega)) j (show j < 8 from hj)
  rw [c.call_slot] at on
  have p : (regionSlice b.stack (extra + 0) 8).Contains (localStack s - 8#64 + BitVec.ofNat 64 j) :=
    c.call_slot.symm ▸ on
  exact ⟨c.stack_canonical (c.stack_inside (extra + 0) 8 (by first | decide | omega) p), c.writable_slice (extra + 0) 8 (by first | decide | omega) p⟩

theorem ExpandCall.code_stack_disjoint {base au s b prk info len} (c : ExpandCall base au s b prk info len)
    {r : Region} (code : ∀ p, r.Contains p → expandCode base p) : b.stack.Disjoint r :=
  fun p h => c.valid.codeReadOnly p (code p h.2) (.inr (.inr h.1))

theorem ExpandCall.sha_canonical {base au s b prk info len} (c : ExpandCall base au s b prk info len)
    {p : Val} (on : (imageRegion (shaAddress base)).Contains p) : canonical p = true :=
  c.canonicalBuffers p (.inl (.inl (.inr (.inr (.inr on)))))

theorem ExpandCall.key_canonical {base au s b prk info len} (c : ExpandCall base au s b prk info len)
    {p : Val} (on : (keyImage base).Contains p) : canonical p = true :=
  c.canonicalBuffers p (.inl (.inl (.inr (.inl on))))

theorem ExpandCall.key_target {base au s b prk info len} (c : ExpandCall base au s b prk info len) :
    canonical (routineAddress base key) = true := by
  have on := caller_region_contains_offset (keyImage base) c.keyValid 0 (by change 0 < key.image.size; decide +kernel)
  exact c.key_canonical (by simpa only [keyImage, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using on)

theorem ExpandCall.sha_target {base au s b prk info len} (c : ExpandCall base au s b prk info len) :
    canonical (shaAddress base) = true := by
  have on := caller_region_contains_offset (imageRegion (shaAddress base)) c.shaValid 0 (by change 0 < image.size; decide +kernel)
  exact c.sha_canonical (by simpa only [imageRegion, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using on)

theorem ExpandCall.sha_loaded_after {base au s b prk info len} (c : ExpandCall base au s b prk info len)
    {t : Cpu} {events} (prior : LinkedExecution base au s events t) : ImageLoaded (shaAddress base) t.mem := by
  intro j hj
  have on := caller_region_contains_offset (imageRegion (shaAddress base)) c.shaValid j hj
  exact (prior.keeps_readonly _ (c.shaReadOnly _ on)).trans (c.shaLoaded j hj)

end Crypto.HKDFSHA256.X86_64
