import Proofs.SHA512Blocks.RISCV64OrdinaryBlockGeometry
import Proofs.Ed25519PublicKey.RISCV64NativeFramePreservation

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.Baseline (Region)
open Crypto.Keccak256 (logical_read_one logical_write_one logical_read64)
open Crypto.ARM64.Imported (caller_region_read caller_region_write read8_of_cell)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.Poly1305.RISCV64 (savedBase aligned_add)
open Crypto.SHA512OneShot.RISCV64 (WordReadSpan)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText forwardEven BorrowedSailTrace)

private theorem evenImage {base : Addr} (aligned : base.toNat % 8 = 0) (off : Nat) (even : off % 2 = 0) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have a : base.toNat % 2 = 0 := by omega
  exact forwardEven base off a even

private theorem tableAligned {base : Addr} (aligned : base.toNat % 8 = 0) :
    (base + 2328#64).toNat % 8 = 0 := aligned_add _ _ aligned (by decide)

private theorem read64AfterNative {P : Addr → Prop} {before after : CPU} {events}
    (path : BorrowedSailTrace P before events after) (address : Addr)
    (untouched : ∀ j : Fin 8, let p := address + BitVec.ofNat 64 j.val
      ((before.mem.perm p).w && !(before.mem.perm p).x) = false) :
    after.mem.read64 address = before.mem.read64 address :=
  read64_eq_of_cells address (fun j => path.keepsUnwritable _ (untouched j))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ordinaryBlockTable {base : Addr} (c : Invocation base)
    (positive : fullCount (updateEntry c.view) ≠ 0#64) (i : Fin 80) :
    let core := fullEntry (updateEntry c.view)
    core.mem.read64 ((constants core).base + wordOffset i.val) = Crypto.Reference.SHA512Block.roundConstant i := by
  let core := fullEntry (updateEntry c.view)
  have stage := ordinaryBlockDispatch c positive
  have geo := (ordinaryBlockGeometryAndWindows c positive).1
  have windows := (ordinaryBlockGeometryAndWindows c positive).2
  obtain ⟨_, path⟩ := ordinaryBlockDispatch_borrowed c positive
  have tableInside (p : Addr) (h : (constants core).Contains p) : c.memory.image.Contains p :=
    regionSlice_inside c.memory.image 2328 640 c.caller.memory.imageValid
      (by change 2328 + 640 ≤ 3032; decide) p (windows.constants ▸ h)
  have tableLoc : (constants core).base = base + 2328#64 := by
    change core.pc + 1544#64 = _
    exact (congrArg (· + 1544#64) stage.pc).trans (by rw [BitVec.add_assoc]; rfl)
  let q := base + 2328#64 + wordOffset i.val
  have pointer : (constants core).base + wordOffset i.val = q := congrArg (· + wordOffset i.val) tableLoc
  have known : c.view.mem.read64 q = _ := (logical_read64 c.memory c.message c.cpu.mem q).trans (c.caller.code.constants i)
  have untouched (j : Fin 8) : let p := q + BitVec.ofNat 64 j.val
      ((c.view.mem.perm p).w && !(c.view.mem.perm p).x) = false := by
    let p := q + BitVec.ofNat 64 j.val
    change ((c.view.mem.perm p).w && !(c.view.mem.perm p).x) = false
    have here : (constants core).Contains p := by
      unfold p q
      rw [← tableLoc, wordOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact Crypto.ARM64.Imported.caller_region_contains_offset _ geo.constantsValid _
        (by change 8 * i.val + j.val < 640; omega)
    cases permitted : ((c.view.mem.perm p).w && !(c.view.mem.perm p).x)
    · rfl
    · rcases c.scoped.write p permitted with digest | privateFrame
      · exact (c.caller.memory.digestImage p ⟨digest, tableInside p here⟩).elim
      · exact (c.caller.memory.frameImage p ⟨privateFrame, tableInside p here⟩).elim
  exact (congrArg (fun p => core.mem.read64 p) pointer).trans ((read64AfterNative path q untouched).trans known)


set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem ordinaryBlockSubcall {base : Addr} (c : Invocation base)
    (positive : fullCount (updateEntry c.view) ≠ 0#64) :
    Subcall (fullEntry (updateEntry c.view)) (fullCount (updateEntry c.view)) := by
  let core := fullEntry (updateEntry c.view)
  let n := fullCount (updateEntry c.view)
  have stage := ordinaryBlockDispatch c positive
  have admission := ordinaryBlockGeometryAndWindows c positive
  have geo := admission.1
  have windows := admission.2
  obtain ⟨_, path⟩ := ordinaryBlockDispatch_borrowed c positive
  let root := c.memory.frame
  let img := c.memory.image
  have stackInside (p : Addr) (h : (frame core).Contains p) : root.Contains p :=
    regionSlice_inside root 0 752 c.caller.memory.frameValid (by change 0 + 752 ≤ 1184; decide) p (windows.frame ▸ h)
  have countInside (p : Addr) (h : (addresses core).countRegion.Contains p) : root.Contains p :=
    regionSlice_inside root 856 8 c.caller.memory.frameValid (by change 856 + 8 ≤ 1184; decide) p (windows.count ▸ h)
  have hashInside (p : Addr) (h : (addresses core).hashRegion.Contains p) : root.Contains p :=
    regionSlice_inside root 864 64 c.caller.memory.frameValid (by change 864 + 64 ≤ 1184; decide) p (windows.hash ▸ h)
  have tableInside (p : Addr) (h : (constants core).Contains p) : img.Contains p :=
    regionSlice_inside img 2328 640 c.caller.memory.imageValid (by change 2328 + 640 ≤ 3032; decide) p (windows.constants ▸ h)
  have payloadInside (p : Addr) (h : ((addresses core).dataRegion n).Contains p) :
      (c.memory.payload c.message).Contains p := by
    have small : 128 * n.toNat ≤ c.message.bytes.size := by
      rw [show n.toNat = _ from logicalCountSize c, Nat.mul_comm]
      exact Nat.div_mul_le_self _ _
    have narrowed := windows.data ▸ h
    change ((regionSlice c.memory.input c.message.offset (128 * n.toNat)).base).toNat ≤ p.toNat ∧
      p.toNat < (regionSlice c.memory.input c.message.offset (128 * n.toNat)).base.toNat + 128 * n.toNat at narrowed
    change (regionSlice c.memory.input c.message.offset (128 * n.toNat)).base.toNat ≤ p.toNat ∧
      p.toNat < (regionSlice c.memory.input c.message.offset (128 * n.toNat)).base.toNat + c.message.bytes.size
    omega
  have readSpan (r : Region) (valid : r.Valid) (shared : ∀ p, r.Contains p → c.memory.reads c.message p)
      (off len : Nat) (fit : off + len ≤ r.bytes) :
      core.mem.canRead (r.base + BitVec.ofNat 64 off) len = true :=
    path.keepsRead _ _ (caller_region_read c.view.mem r valid (fun p h => logical_read_one c.caller.memory (shared p h)) _ _ fit)
  have writeSpan (r : Region) (valid : r.Valid) (inside : ∀ p, r.Contains p → root.Contains p)
      (off len : Nat) (fit : off + len ≤ r.bytes) :
      core.mem.canWrite (r.base + BitVec.ofNat 64 off) len = true := by
    change core.mem.allPerm (fun p => p.w && !p.x) (r.base + BitVec.ofNat 64 off) len = true
    rw [allPerm_eq_of_perm path.permissions]
    exact caller_region_write c.view.mem r valid
      (fun p h => logical_write_one c.caller.memory (.inr (inside p h))) off len fit
  have text : CallerText Image.RISCV64 core.pc 1540 core := by
    have linked := c.codeSlice Image.RISCV64 784 1540 (by decide) (by decide) (by decide +kernel) c.caller.code.blocksCode
    exact (congrArg (fun p => CallerText Image.RISCV64 p 1540 core) stage.pc).mpr (linked.native path)
  have tableLoc : (constants core).base = base + 2328#64 := by
    change core.pc + 1544#64 = _
    exact (congrArg (· + 1544#64) stage.pc).trans (by rw [BitVec.add_assoc]; rfl)
  have frameAlign : (localBase core).toNat % 8 = 0 := by
    have f : localBase core = c.view.reg 2#5 - 1184#64 := by
      change core.reg 2#5 - 752#64 = _
      rw [stage.stack, BitVec.sub_sub]
      rfl
    rw [f, BitVec.toNat_sub]
    have a := c.caller.stackAligned
    change (2^64 - 1184 + (c.cpu.reg 2#5).toNat) % 2^64 % 8 = 0
    omega
  have positiveNat : 0 < 128 * n.toNat := by
    have nv : n.toNat ≠ 0 := fun z => positive (BitVec.eq_of_toNat_eq z)
    omega
  have native : NativeMemory core n.toNat := by
    refine ⟨text, (congrArg (fun p : Addr => p.toNat % 2 = 0) stage.pc).mpr
      (evenImage c.caller.imageAligned 784 (by decide)), ?_, frameAlign, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, geo.alignment.2.2, ?_⟩
    · exact c.spanRAM (frame core) geo.frameValid (by change 0 < 752; decide) (fun p h => .inr (.inr (stackInside p h)))
    · intro j fit
      exact readSpan (frame core) geo.frameValid (fun p h => .inr (.inr (.inl (stackInside p h)))) j 1 (by change j + 1 ≤ 752; omega)
    · intro j fit
      exact writeSpan (frame core) geo.frameValid stackInside j 1 (by change j + 1 ≤ 752; omega)
    · rw [← local_saved_base core]
      exact writeSpan (frame core) geo.frameValid stackInside 640 104 (by change 640 + 104 ≤ 752; decide)
    · refine ⟨c.spanRAM (addresses core).hashRegion geo.hashValid (by change 0 < 64; decide)
        (fun p h => .inr (.inr (hashInside p h))), geo.alignment.1, ?_⟩
      intro i fit
      exact readSpan (addresses core).hashRegion geo.hashValid (fun p h => .inr (.inr (.inl (hashInside p h))))
        (8 * i) 8 (by change 8 * i + 8 ≤ 64; omega)
    · intro i fit
      exact writeSpan (addresses core).hashRegion geo.hashValid hashInside (8 * i) 8 (by change 8 * i + 8 ≤ 64; omega)
    · refine ⟨c.spanRAM (constants core) geo.constantsValid (by change 0 < 640; decide) (fun p h => .inl (.inr (tableInside p h))),
        (congrArg (fun p : Addr => p.toNat % 8 = 0) tableLoc).mpr (tableAligned c.caller.imageAligned), ?_⟩
      intro i fit
      exact readSpan (constants core) geo.constantsValid (fun p h => .inr (.inr (.inr (tableInside p h))))
        (8 * i) 8 (by change 8 * i + 8 ≤ 640; omega)
    · exact c.spanRAM ((addresses core).dataRegion n) geo.dataValid positiveNat
        (fun p h => .inl (.inl (c.caller.memory.payload_inside (payloadInside p h))))
    · intro j fit
      exact readSpan ((addresses core).dataRegion n) geo.dataValid (fun p h => .inr (.inl (payloadInside p h)))
        j 1 (by change j + 1 ≤ 128 * n.toNat; omega)
    · exact c.spanRAM (addresses core).countRegion geo.countValid (by change 0 < 8; decide)
        (fun p h => .inr (.inr (countInside p h)))
    · simpa only [show (BitVec.ofNat 64 0 : Addr) = 0#64 from rfl, BitVec.add_zero] using
        readSpan (addresses core).countRegion geo.countValid (fun p h => .inr (.inr (.inl (countInside p h)))) 0 8 (by change 0 + 8 ≤ 8; decide)
  refine ⟨geo, native, stage.countValue, (congrArg (fun p : Addr => p.toNat % 2 = 0) stage.link).mpr
    (evenImage c.caller.imageAligned 338 (by decide)), ordinaryBlockTable c positive⟩

end Crypto.SHA512Blocks.RISCV64.Caller
