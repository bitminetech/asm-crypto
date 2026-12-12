import Proofs.Ed25519PointDecode.X86StageAreas

namespace Crypto.Ed25519.PointDecode.X86_64

open X86 Crypto.Baseline
open Crypto.Keccak256 (byteLength)
open Crypto.X25519.Add (fieldRegion)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_valid slice_inside disjointSlices alignedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

theorem Slot.field {base : Val} (c : Caller base) (a : Slot) : fieldRegion (a.area c).base = a.area c := by
  cases a <;> rfl

private theorem literalLimits (off : Nat) (h : (Slot.literal off).Valid) : off + 32 ≤ 2352 ∧ off % 8 = 0 := by
  simp only [Slot.Valid, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> decide

theorem Slot.extent {base : Val} (c : Caller base) (a : Slot) (valid : a.Valid) : (a.area c).Valid := by
  cases a with
  | «local» off =>
    change off % 32 = 0 ∧ off + 32 ≤ 352 at valid
    exact slice_valid c.storageValid (by omega : 240 + off + 32 ≤ 648) (by decide)
  | literal off => exact slice_valid c.linkedValid (literalLimits off valid).1 (by decide)
  | result => exact slice_valid c.outputValid (by change 96 + 32 ≤ 128; decide) (by decide)

theorem Slot.aligned {base : Val} (c : Caller base) (a : Slot) (valid : a.Valid) : (a.area c).base.toNat % 8 = 0 := by
  cases a with
  | «local» off =>
    change off % 32 = 0 ∧ off + 32 ≤ 352 at valid
    have stack : (storage c.cpu).base.toNat % 8 = 0 := by
      unfold storage
      rw [BitVec.toNat_sub_of_le (show 648#64 ≤ c.cpu.regs.get .rsp from c.stackFits)]
      have high := c.stackFits
      have low := c.stackAligned
      change ((c.cpu.regs.get .rsp).toNat - 648) % 8 = 0
      omega
    exact alignedOffset _ _ stack (by rw [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]; omega)
  | literal off => exact alignedOffset _ _ c.baseAligned (by rw [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]; exact (literalLimits off valid).2)
  | result => exact alignedOffset _ _ c.outputAligned (by decide : (96#64).toNat % 8 = 0)

theorem Slot.contains {base : Val} (c : Caller base) (a : Slot) (valid : a.Valid) {p : Val}
    (hit : (a.area c).Contains p) :
    match a with
    | .local _ => (storage c.cpu).Contains p
    | .literal _ => (linkedArea base).Contains p
    | .result => (callerOutput c.cpu).Contains p := by
  cases a with
  | «local» off =>
    change off % 32 = 0 ∧ off + 32 ≤ 352 at valid
    exact slice_inside c.storageValid (by omega : 240 + off + 32 ≤ 648) (by decide) p hit
  | literal off => exact slice_inside c.linkedValid (literalLimits off valid).1 (by decide) p hit
  | result => exact slice_inside c.outputValid (by change 96 + 32 ≤ 128; decide) (by decide) p hit

theorem Slot.readGrant {base : Val} (c : Caller base) (a : Slot) (valid : a.Valid) (r : a.Readable = true) :
    ∀ p, (a.area c).Contains p → canonical p = true ∧ c.clipped.readable p := by
  intro p hit
  have some := a.contains c valid hit
  cases a with
  | «local» off => exact c.stackReadable some
  | literal off =>
    have held : (Borrowed base c.cpu).protected p := .inl (.inl some)
    exact ⟨c.address p held, c.literalRead off valid p hit, held⟩
  | result => contradiction

theorem Slot.writeGrant {base : Val} (c : Caller base) (a : Slot) (valid : a.Valid) (w : a.Writable = true) :
    ∀ p, (a.area c).Contains p → canonical p = true ∧ c.clipped.writable p := by
  intro p hit
  have some := a.contains c valid hit
  cases a with
  | «local» off => exact c.stackWritable some
  | literal off => contradiction
  | result => exact c.outputWritable some

theorem Slot.apart {base : Val} (c : Caller base) {a b : Slot} (aValid : a.Valid) (bValid : b.Valid)
    (aWrite : a.Writable = true) (bRead : b.Readable = true) (different : a ≠ b) :
    (a.area c).Disjoint (b.area c) := by
  intro p ⟨dst, src⟩
  have da := a.contains c aValid dst
  have sb := b.contains c bValid src
  cases a with
  | literal _ => contradiction
  | result =>
    cases b with
    | «local» _ => exact c.stackOutput p ⟨sb, da⟩
    | literal _ => exact c.outputSeparate p da (.inl sb)
    | result => contradiction
  | «local» x =>
    cases b with
    | literal _ => exact c.stackSeparate p da (.inl sb)
    | result => contradiction
    | «local» y =>
      have hx : x % 32 = 0 ∧ x + 32 ≤ 352 := aValid
      have hy : y % 32 = 0 ∧ y + 32 ≤ 352 := bValid
      have ne : x ≠ y := fun same => different (congrArg Slot.local same)
      rcases Nat.lt_or_gt_of_ne ne with less | more
      · exact disjointSlices c.storageValid (by omega : 240 + x + 32 ≤ 648) (by omega : 240 + y + 32 ≤ 648)
          (by decide) (by decide) (by omega) p ⟨dst, src⟩
      · exact disjointSlices c.storageValid (by omega : 240 + y + 32 ≤ 648) (by omega : 240 + x + 32 ≤ 648)
          (by decide) (by decide) (by omega) p ⟨src, dst⟩

def workSlice {base : Val} (c : Caller base) (off count : Nat) : Region := slice (storage c.cpu) off count

theorem Slot.workApart {base : Val} (c : Caller base) {a : Slot} (valid : a.Valid)
    {off count : Nat} (fits : off + count ≤ 240) (positive : 0 < count) :
    (workSlice c off count).Disjoint (a.area c) := by
  intro p ⟨ws, dst⟩
  have long : off + count ≤ 648 := by omega
  have held := slice_inside c.storageValid long positive p ws
  have elsewhere := a.contains c valid dst
  cases a with
  | «local» n =>
    have vn : n % 32 = 0 ∧ n + 32 ≤ 352 := valid
    exact disjointSlices c.storageValid long (by omega : 240 + n + 32 ≤ 648)
      positive (by decide) (by omega) p ⟨ws, dst⟩
  | literal _ => exact c.stackSeparate p held (.inl elsewhere)
  | result => exact c.stackOutput p ⟨held, elsewhere⟩

theorem Placement.dispatchLink {base : Val} {c : Caller base} {s : Cpu} (p : Placement base c s) :
    X86_64.dispatchLink s = workSlice c 232 8 := by
  unfold X86_64.dispatchLink workSlice slice
  rw [p.stack, frameBase_eq]
  congr 1
  bv_omega

theorem Slot.codeApart {base : Val} (c : Caller base) {a : Slot} (valid : a.Valid)
    (w : a.Writable = true) (r : Routine) : (a.area c).Disjoint (r.area base) := by
  intro p ⟨dst, text⟩
  have some := a.contains c valid dst
  have code : (Borrowed base c.cpu).shared p := .inl (r.inside c.linkedValid p text)
  cases a with
  | «local» _ => exact c.stackSeparate p some code
  | literal _ => contradiction
  | result => exact c.outputSeparate p some code

theorem NativePath.keepsImage {base : Val} {c : Caller base} {s t : Cpu} {events : List Crypto.X86_64.Event}
    (path : NativePath base c.clipped s events t) (r : Routine) (loaded : loaded r.image (r.address base) s) :
    Crypto.X86_64.FieldReplay.loaded r.image (r.address base) t := by
  intro j fit
  have inCode := caller_region_contains_offset _ (r.valid c.linkedValid) j fit
  have shared : (Borrowed base c.cpu).shared (r.address base + BitVec.ofNat 64 j) :=
    .inl (r.inside c.linkedValid _ inCode)
  have stable := path.keeps _ (fun e seen writing =>
    ((path.accesses c.permissions e seen).2.1 _ writing).elim
      (fun h => c.stackSeparate _ h shared) (fun h => c.outputSeparate _ h shared))
  simpa only [stable] using loaded j fit

end Crypto.Ed25519.PointDecode.X86_64
