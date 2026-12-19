import Proofs.BlsMillerLoop.SeedMemory

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsMillerLoop

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.BlsMiller (Allows)
open Crypto.BlsFp12Conjugate (copiedRegion prefix_valid prefix_subset slice_valid slice_inside)
open Crypto.BlsFp12CyclotomicPow.ARM64 (initializeOne)

/-- A fixed-width disjoint copy, common to coordinates and the Montgomery one limb block. -/
structure CopyAccess (read write : Word → Prop) (dst src : Word) (count : Nat) : Prop where
  dest : (copiedRegion dst count).Valid
  source : (copiedRegion src count).Valid
  apart : (copiedRegion dst count).Disjoint (copiedRegion src count)
  reads : Allows read (copiedRegion src count)
  writes : Allows write (copiedRegion dst count)

structure OneAccess (read write : Word → Prop) (dst src : Word) (zeros : Nat) : Prop where
  first : CopyAccess read write dst src 6
  tail : (copiedRegion (dst+48#64) zeros).Valid
  clear : Allows write (copiedRegion (dst+48#64) zeros)

variable {b : Buffers} {k : Stack} {m : Arm64.Memory}
  {src dst : Word} {i n : Nat} {read write : Word → Prop}

theorem CopyAccess.shorter (h : CopyAccess read write dst src n) (small : i ≤ n) :
    CopyAccess read write dst src i :=
  ⟨prefix_valid small h.dest,prefix_valid small h.source,
    fun _ hit => h.apart _ ⟨prefix_subset small hit.1,prefix_subset small hit.2⟩,
    fun p hit => h.reads p (prefix_subset small hit),fun p hit => h.writes p (prefix_subset small hit)⟩

theorem Access.xy (a : Access b k.full read write) (idx : i < b.count) :
    CopyAccess read write (b.row i+288#64) (b.row i) 36 := by
  have valid := a.frame.buffers.record_at idx
  exact ⟨target_valid valid,source_valid valid,flip (apart valid),
    fun p h => a.reads p (.inl (row_inside a.frame.buffers.entries idx (source_inside h))),
    fun p h => a.writes p (.inr (.inr (.inr ⟨i,idx,h⟩)))⟩

theorem Access.one (a : Access b k.full read write) (pool : OnePool b k m src)
    (rd : Allows read (copiedRegion src 6)) (valid : (copiedRegion dst (6+n)).Valid)
    (incl : ∀ p, (copiedRegion dst (6+n)).Contains p → written b k.full p) (positive : 0 < n) :
    OneAccess read write dst src n := by
  have first (p : Word) (hit : (copiedRegion dst 6).Contains p) :=
    incl p (prefix_subset (by omega : 6 ≤ 6+n) hit)
  have fit : 48+8*n ≤ (copiedRegion dst (6+n)).bytes := by change _ ≤ 8*(6+n);omega
  exact ⟨⟨prefix_valid (by omega : 6 ≤ 6+n) valid,pool.area.valid,
    fun p hit => pool.area.outside p (first p hit.1) hit.2,rd,fun p h => a.writes p (first p h)⟩,
    slice_valid _ 48 (8*n) valid fit (by omega),
    fun p h => a.writes p (incl p (slice_inside _ 48 (8*n) valid fit (by omega) p h))⟩

theorem Access.z (a : Access b k.full read write) (pool : OnePool b k m src)
    (rd : Allows read (copiedRegion src 6)) (idx : i < b.count) :
    OneAccess read write (b.row i+480#64) src 6 := by
  obtain ⟨_,valid,_,inside,_⟩ := target_split (a.frame.buffers.record_at idx)
  exact a.one pool rd valid (fun p h => .inr (.inr (.inr ⟨i,idx,inside p h⟩))) (by decide : 0 < 6)

theorem Access.initial (a : Access b k.full read write) (pool : OnePool b k m src)
    (rd : Allows read (copiedRegion src 6)) : OneAccess read write b.f src 66 :=
  a.one pool rd a.frame.buffers.output (fun _ h => .inl h) (by decide : 0 < 66)

theorem seed_impact (frame : Frame b k.full) (fits : k.fits) (idx : i < b.count) :
    Impact b k m (seedMemory m (b.row i) src) := by
  have valid := frame.buffers.record_at idx
  exact ⟨fun p no => seed_outside valid src m p (fun hit => no (.inr (.inr (.inr ⟨i,idx,hit⟩)))),
    fun p h => seed_outside valid src m p (fun hit => frame.entries p
      ⟨Stack.local_in fits p h,row_inside frame.buffers.entries idx (target_inside valid hit)⟩)⟩

theorem initial_impact (frame : Frame b k.full) (fits : k.fits) :
    Impact b k m (initializeOne m b.f src) :=
  ⟨fun p no => initialized_outside frame.buffers p (fun hit => no (.inl hit)),
    fun p h => initialized_outside frame.buffers p (fun hit => frame.output p ⟨Stack.local_in fits p h,hit⟩)⟩

#print axioms CopyAccess.shorter
#print axioms Access.xy
#print axioms Access.one
#print axioms Access.z
#print axioms Access.initial
#print axioms seed_impact
#print axioms initial_impact

end Crypto.BlsMillerLoop
