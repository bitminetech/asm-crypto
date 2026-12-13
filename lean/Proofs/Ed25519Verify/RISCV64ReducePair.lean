import Proofs.Ed25519Verify.RISCV64HashPair

namespace Crypto.Ed25519.Verify.RISCV64.Reduce

open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.SailPort
open Crypto.Baseline
open Crypto.Ed25519.ScalarReduce.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText)
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Contained)
open Crypto.Ed25519.FePow.RISCV64 (ByteArea)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint)
open Crypto.ARM64.Imported (address_reconstruct caller_region_contains_offset)

set_option maxRecDepth 16000
set_option maxHeartbeats 3500000

abbrev reduceBase (base : Addr) := base + 0x300#64

structure ABI (base : Addr) (root s : CPU) : Prop where
  pc : s.pc = reduceBase base
  stack : s.reg 2#5 = root.reg 2#5 - 720#64
  input : s.reg 10#5 = s.reg 2#5 + 384#64
  output : s.reg 11#5 = s.reg 2#5 + 448#64
  returns : s.reg 1#5 = base + 230#64

structure Input (base : Addr) (root s : CPU) (scope : BorrowScope) where
  frames : RootStack root s
  baseAligned : base.toNat % 8 = 0
  text : ∀ t : Text, CallerText t.bytes (t.address (reduceBase base)) (t.region (reduceBase base)).bytes s
  textHeld : ∀ (t : Text) p, (t.region (reduceBase base)).Contains p → scope.protected p
  textApart : ∀ t : Text, (rootFrame root).Disjoint (t.region (reduceBase base))
  pool : ReadArea scope s (poolRegion (reduceBase base))
  poolApart : (rootFrame root).Disjoint (poolRegion (reduceBase base))
  poolWords : ∀ i : Fin 17, s.mem.read64 ((poolRegion (reduceBase base)).base + BitVec.ofNat 64 (8 * i.val)) =
    BitVec.ofNat 64 Crypto.Ed25519.ScalarReduce.modulusWords[i.val]!
  owns : ∀ p, (workArea root).Contains p → scope.exclusive p

theorem geometry {base root s} (a : ABI base root s) :
    stackRegion s = regionSlice (rootFrame root) 1008 272 ∧
      inputRegion s = regionSlice (rootFrame root) 1664 64 ∧
      outputRegion s = regionSlice (rootFrame root) 1728 32 := by
  refine ⟨(childSlice a.stack (n := 272) (by decide)).symm, ?_, ?_⟩
  · rw [show 1664 = 1280 + 384 from rfl, slotSlice a.stack]
    show (⟨s.reg 10#5,64⟩ : Region) = _
    rw [a.input]
    rfl
  · rw [show 1728 = 1280 + 448 from rfl, slotSlice a.stack]
    show (⟨s.reg 11#5,32⟩ : Region) = _
    rw [a.output]
    rfl

theorem byteRAM {r : Region} {p} (ram : RAMWindow r.base r.bytes) (hit : r.Contains p) : RAMWindow p 1 := by
  refine ⟨ram.1.trans hit.1, ?_⟩
  have hi := hit.2
  have upper := ram.2
  change p.toNat < r.base.toNat + r.bytes at hi
  omega

private theorem delta {r : Region} {p} (h : r.Contains p) : (p - r.base).toNat < r.bytes := by
  rw [BitVec.toNat_sub_of_le h.1]
  have hi := h.2
  change p.toNat < r.base.toNat + r.bytes at hi
  have lo := h.1
  omega

private theorem reads {s : CPU} {p addr n} (area : ByteArea s addr n)
    (hit : (⟨addr, n⟩ : Region).Contains p) : s.mem.canRead p 1 = true :=
  (congrArg (fun q => s.mem.canRead q 1) (address_reconstruct addr p)).symm.trans (area.read _ (delta hit))

private theorem writes {s : CPU} {p addr n} (area : ByteArea s addr n)
    (hit : (⟨addr, n⟩ : Region).Contains p) : s.mem.canWrite p 1 = true :=
  (congrArg (fun q => s.mem.canWrite q 1) (address_reconstruct addr p)).symm.trans (area.write _ (delta hit))

def Input.admit {base root s scope} (i : Input base root s scope) (a : ABI base root s) :
    Invocation (reduceBase base) := by
  have geometry := geometry a
  let frame := i.frames
  let scratch : ByteArea s (stackRegion s).base 272 := geometry.1.symm ▸ frame.slice 1008 272 (by decide) (by decide) (by decide)
  let source : ByteArea s (inputRegion s).base 64 := geometry.2.1.symm ▸ frame.slice 1664 64 (by decide) (by decide) (by decide)
  let dest : ByteArea s (outputRegion s).base 32 := geometry.2.2.symm ▸ frame.slice 1728 32 (by decide) (by decide) (by decide)
  have excludes {r : Region} {off len : Nat} (apart : (rootFrame root).Disjoint r)
      (fit : off + len ≤ 2000) (p : Addr) (h : (regionSlice (rootFrame root) off len).Contains p ∧ r.Contains p) : False :=
    apart p ⟨regionSlice_inside _ off len frame.ram.noWrap fit p h.1, h.2⟩
  refine ⟨s, a.pc, (fun t => (i.text t).loaded), (fun t => (i.text t).ram.noWrap),
    (fun t => (i.text t).exec), even_add (by have := i.baseAligned; omega) 768 (by decide),
    ⟨i.pool.ram.noWrap, i.pool.read⟩, i.poolWords, ⟨source.ram.noWrap, fun _ h => reads source h⟩,
    ⟨scratch.ram.noWrap, fun _ h => reads scratch h⟩, dest.ram.noWrap, ?_, (fun _ h => writes scratch h),
    (fun _ h => writes dest h), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, source.aligned, dest.aligned, ?_⟩
  · rw [geometry.2.1, geometry.2.2]
    exact regionSlices_disjoint _ 1664 64 1728 32 frame.ram.noWrap (by decide) (by change _ ≤ 2000; decide)
  · rw [geometry.1, geometry.2.1]
    exact regionSlices_disjoint _ 1008 272 1664 64 frame.ram.noWrap (by decide) (by change _ ≤ 2000; decide)
  · rw [geometry.1, geometry.2.2]
    exact regionSlices_disjoint _ 1008 272 1728 32 frame.ram.noWrap (by decide) (by change _ ≤ 2000; decide)
  · rw [geometry.1]
    exact excludes i.poolApart (by decide)
  · rw [geometry.2.2]
    exact excludes i.poolApart (by decide)
  · intro t
    rw [geometry.1]
    exact excludes (i.textApart t) (by decide)
  · intro t
    rw [geometry.2.2]
    exact excludes (i.textApart t) (by decide)
  · change (s.reg 2#5).toNat % 16 = 0
    rw [a.stack, BitVec.toNat_sub_of_le (by change 720 ≤ (root.reg 2#5).toNat; have := frame.enough; omega)]
    change ((root.reg 2#5).toNat - 720) % 16 = 0
    have := frame.aligned
    have := frame.enough
    omega
  · change (s.reg 1#5).toNat % 2 = 0
    rw [a.returns]
    exact even_add (by have := i.baseAligned; omega) 230 (by decide)
  · change (base + 0x300#64 + 0x1428#64).toNat % 8 = 0
    rw [BitVec.add_assoc]
    exact Crypto.Poly1305.RISCV64.aligned_add _ _ i.baseAligned (by decide)

theorem Input.contained {base root s scope} (i : Input base root s scope) (a : ABI base root s) :
    Contained (scopeAt (reduceBase base) s) scope := by
  obtain ⟨scratch, source, dest⟩ := geometry a
  have valid : (workArea root).Valid := by
    change ((rootFrame root).base + 0#64).toNat + 1888 ≤ 2^64
    simpa only [BitVec.add_zero] using
      (i.frames.ram.offset (by decide : 0 + 1888 ≤ 2000) (by decide)).noWrap
  have inside {off n p} (fit : off + n ≤ 1888) (h : (regionSlice (rootFrame root) off n).Contains p) :
      scope.exclusive p := by
    apply i.owns p
    apply regionSlice_inside (workArea root) off n valid fit p
    simpa only [workArea, regionSlice, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using h
  have writes (p : Addr) (h : (scopeAt (reduceBase base) s).exclusive p) : scope.exclusive p :=
    h.elim (fun h => inside (by decide : 1008 + 272 ≤ 1888) (scratch ▸ h))
      (fun h => inside (by decide : 1728 + 32 ≤ 1888) (dest ▸ h))
  refine ⟨?_, writes⟩
  intro p h
  rcases h with (⟨txt, h⟩ | h | ⟨h, _⟩) | h
  · exact i.textHeld txt p h
  · exact i.pool.holds p h
  · exact .inr (inside (by decide : 1664 + 64 ≤ 1888) (source ▸ h))
  · exact .inr (writes p h)

theorem Input.placement {base root s scope} (i : Input base root s scope) (a : ABI base root s)
    (held : HoldsText (reduceBase base) (scopeAt (reduceBase base) s)) :
    SailPlacement (reduceBase base) (scopeAt (reduceBase base) s) := by
  obtain ⟨scratch, source, dest⟩ := geometry a
  have ram := i.frames.ram
  refine ⟨held, (fun txt => (i.text txt).ram), ?_⟩
  intro p hit
  rcases hit with (⟨txt, h⟩ | h | ⟨h, _⟩) | h | h
  · exact byteRAM (i.text txt).ram h
  · exact byteRAM i.pool.ram h
  · exact byteRAM (r := regionSlice (rootFrame root) 1664 64)
      (ram.offset (k := 1664) (size := 64) (by decide) (by decide)) (source ▸ h)
  · exact byteRAM (r := regionSlice (rootFrame root) 1008 272)
      (ram.offset (k := 1008) (size := 272) (by decide) (by decide)) (scratch ▸ h)
  · exact byteRAM (r := regionSlice (rootFrame root) 1728 32)
      (ram.offset (k := 1728) (size := 32) (by decide) (by decide)) (dest ▸ h)

end Crypto.Ed25519.Verify.RISCV64.Reduce
