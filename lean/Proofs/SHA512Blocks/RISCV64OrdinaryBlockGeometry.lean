import Proofs.SHA512Blocks.RISCV64OrdinaryBlockDispatch

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.Poly1305.RISCV64 (reservedStack)

private theorem addAligned {p : Addr} {n : Nat} (a : p.toNat % 8 = 0) (b : n % 8 = 0) :
    (p + BitVec.ofNat 64 n).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem logicalCountSize {base : Addr} (call : Invocation base) :
    (fullCount (updateEntry call.view)).toNat = call.message.bytes.size / 128 := by
  rw [(ordinaryUpdateGate_view call).count, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt call.caller.memory.countFits, Nat.shiftRight_eq_div_pow]

private theorem rootAddress (s : CPU) (n : Nat) (fits : n ≤ 1184) :
    s.reg 2#5 - BitVec.ofNat 64 n = s.reg 2#5 - 1184#64 + BitVec.ofNat 64 (1184 - n) := by
  have h : (1184#64 : Addr) = BitVec.ofNat 64 n + BitVec.ofNat 64 (1184 - n) := by
    rw [← BitVec.ofNat_add, Nat.add_sub_of_le fits]
  rw [h, ← BitVec.sub_sub, BitVec.sub_add_cancel]

structure OrdinaryBlockWindows {base : Addr} (call : Invocation base) (core : CPU) (n : Addr) : Prop where
  hash : (addresses core).hashRegion = regionSlice call.memory.frame 864 64
  count : (addresses core).countRegion = regionSlice call.memory.frame 856 8
  data : (addresses core).dataRegion n = regionSlice call.memory.input call.message.offset (128 * n.toNat)
  frame : RISCV64.frame core = regionSlice call.memory.frame 0 752
  code : RISCV64.code core = regionSlice call.memory.image 784 1540
  constants : RISCV64.constants core = regionSlice call.memory.image 2328 640
  dataFits : call.message.offset + 128 * n.toNat ≤ call.memory.input.bytes

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2300000 in
theorem ordinaryBlockGeometryAndWindows {base : Addr} (call : Invocation base)
    (present : fullCount (updateEntry call.view) ≠ 0#64) :
    let core := fullEntry (updateEntry call.view)
    let count := fullCount (updateEntry call.view)
    EntryMemory (addresses core) count (frame core) (code core) (constants core) (link core) ∧
      OrdinaryBlockWindows call core count := by
  let s := call.view
  let core := fullEntry (updateEntry s)
  let n := fullCount (updateEntry s)
  let stack := call.memory.frame
  let input := call.memory.input
  let image := call.memory.image
  let a := addresses core
  change EntryMemory a n (frame core) (code core) (constants core) (link core) ∧ OrdinaryBlockWindows call core n
  have mem := call.caller.memory
  have native := ordinaryBlockDispatch call present
  have hash : a.hashRegion = regionSlice stack 864 64 :=
    congrArg (fun p : Addr => Region.mk p 64) (native.context.trans (rootAddress s 320 (by decide)))
  have countLocation : s.reg 2#5 - 432#64 + 104#64 = stack.base + 856#64 := by
    change s.reg 2#5 - 432#64 + 104#64 = s.reg 2#5 - 1184#64 + 856#64
    have h := rootAddress s 432 (by decide)
    calc
      _ = (s.reg 2#5 - 1184#64 + 752#64) + 104#64 := congrArg (· + 104#64) h
      _ = _ := by rw [BitVec.add_assoc]; rfl
  have value : a.countRegion = regionSlice stack 856 8 :=
    congrArg (fun p : Addr => Region.mk p 8) (native.countPointer.trans countLocation)
  have data : a.dataRegion n = regionSlice input call.message.offset (128 * n.toNat) :=
    congrArg (fun p : Addr => Region.mk p (128 * n.toNat)) native.payload
  have codeShape : code core = regionSlice image 784 1540 :=
    congrArg (fun p : Addr => Region.mk p 1540) native.pc
  have tableShape : constants core = regionSlice image 2328 640 := by
    refine (congrArg (fun p : Addr => Region.mk (p + 1544#64) 640) native.pc).trans ?_
    change (⟨base + 784#64 + 1544#64, 640⟩ : Region) = ⟨base + 2328#64, 640⟩
    rw [BitVec.add_assoc]
    rfl
  have frameShape : frame core = regionSlice stack 0 752 := by
    refine (congrArg (fun p : Addr => Region.mk (p - 752#64) 752) native.stack).trans ?_
    change (⟨(s.reg 2#5 - 432#64) - 752#64, 752⟩ : Region) = ⟨stack.base + 0#64, 752⟩
    rw [BitVec.sub_sub, BitVec.add_zero]
    rfl
  have linkShape : link core = regionSlice image 338 0 :=
    congrArg (fun p : Addr => Region.mk p 0) native.link
  have fit : call.message.offset + 128 * n.toNat ≤ input.bytes := by
    have scaled := congrArg (fun k => call.message.offset + 128 * k) (logicalCountSize call)
    have ext : call.message.offset + call.message.bytes.size ≤ call.extent := mem.usedExtent
    have chunks := Nat.div_mul_le_self call.message.bytes.size 128
    rw [Nat.mul_comm] at chunks
    have bounded : call.message.offset + 128 * (call.message.bytes.size / 128) ≤ call.extent := by omega
    calc
      call.message.offset + 128 * n.toNat = call.message.offset + 128 * (call.message.bytes.size / 128) := scaled
      _ ≤ input.bytes := bounded
  have aligned : stack.base.toNat % 8 = 0 := by
    change ((s.reg 2#5 - 1184#64).toNat % 8) = 0
    rw [BitVec.toNat_sub]
    have := call.caller.stackAligned
    change (2^64 - 1184 + (call.cpu.reg 2#5).toNat) % 2^64 % 8 = 0
    omega
  have hashShape : a.hash = stack.base + BitVec.ofNat 64 864 := native.context.trans (rootAddress s 320 (by decide))
  have valueShape : a.count = stack.base + BitVec.ofNat 64 856 := native.countPointer.trans countLocation
  have dataShape : a.data = input.base + BitVec.ofNat 64 call.message.offset := native.payload
  have frameFits : 0 + 752 ≤ stack.bytes := by change 0 + 752 ≤ 1184; decide
  have hashFits : 864 + 64 ≤ stack.bytes := by change 864 + 64 ≤ 1184; decide
  have countFits : 856 + 8 ≤ stack.bytes := by change 856 + 8 ≤ 1184; decide
  have linkFits : 338 + 0 ≤ image.bytes := by change 338 + 0 ≤ 3032; decide
  have codeFits : 784 + 1540 ≤ image.bytes := by change 784 + 1540 ≤ 3032; decide
  have tableFits : 2328 + 640 ≤ image.bytes := by change 2328 + 640 ≤ 3032; decide
  refine ⟨?_, ⟨hash, value, data, frameShape, codeShape, tableShape, fit⟩⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hashShape]; exact addAligned aligned (by decide)
  · rw [dataShape]; exact addAligned call.caller.inputAligned mem.layout.2.1
  · rw [valueShape]; exact addAligned aligned (by decide)
  · rw [hash]; exact regionSlice_valid _ _ _ mem.frameValid hashFits
  · rw [value]; exact regionSlice_valid _ _ _ mem.frameValid countFits
  · rw [data]; exact regionSlice_valid _ _ _ mem.inputValid fit
  · rw [frameShape]; exact regionSlice_valid _ _ _ mem.frameValid frameFits
  · rw [codeShape]; exact regionSlice_valid _ _ _ mem.imageValid codeFits
  · rw [tableShape]; exact regionSlice_valid _ _ _ mem.imageValid tableFits
  · rw [linkShape]; exact regionSlice_valid _ _ _ mem.imageValid linkFits
  · rw [hash, frameShape]
    intro p both
    exact regionSlices_disjoint stack 0 752 864 64 mem.frameValid (by decide) hashFits p ⟨both.2, both.1⟩
  · intro p read written
    have outer : stack.Contains p := by
      rcases written with h | f
      · exact regionSlice_inside stack 864 64 mem.frameValid hashFits p (hash ▸ h)
      · exact regionSlice_inside stack 0 752 mem.frameValid frameFits p (frameShape ▸ f)
    rcases read with payload | countPtr | text | table | ret
    · exact mem.frameInput p ⟨outer, regionSlice_inside input _ _ mem.inputValid fit p (data ▸ payload)⟩
    · rcases written with h | f
      · exact regionSlices_disjoint stack 856 8 864 64 mem.frameValid (by decide) hashFits p ⟨value ▸ countPtr, hash ▸ h⟩
      · exact regionSlices_disjoint stack 0 752 856 8 mem.frameValid (by decide) countFits p ⟨frameShape ▸ f, value ▸ countPtr⟩
    · exact mem.frameImage p ⟨outer, regionSlice_inside image 784 1540 mem.imageValid codeFits p (codeShape ▸ text)⟩
    · exact mem.frameImage p ⟨outer, regionSlice_inside image 2328 640 mem.imageValid tableFits p (tableShape ▸ table)⟩
    · exact mem.frameImage p ⟨outer, regionSlice_inside image 338 0 mem.imageValid linkFits p (linkShape ▸ ret)⟩

theorem ordinaryBlockGeometry {base : Addr} (call : Invocation base)
    (present : fullCount (updateEntry call.view) ≠ 0#64) :
    let core := fullEntry (updateEntry call.view)
    EntryMemory (addresses core) (fullCount (updateEntry call.view)) (frame core) (code core) (constants core) (link core) :=
  (ordinaryBlockGeometryAndWindows call present).1

end Crypto.SHA512Blocks.RISCV64.Caller
