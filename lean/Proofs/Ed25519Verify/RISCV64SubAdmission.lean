import Proofs.Ed25519Verify.RISCV64SubPair
import Proofs.Ed25519Verify.RISCV64ReadResources

namespace Crypto.Ed25519.Verify.RISCV64.Subtract

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText)
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Contained)
open Crypto.Ed25519.Sub.RISCV64 (instructions)
open Crypto.Ed25519.Sub.RISCV64.Standard (Invocation codeRegion callScope resultAddr leftAddr rightAddr)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint)
open Crypto.X25519.Add (fieldRegion)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset canExec_cells_eq)

abbrev subtractBase (base : Addr) := base + 0x15c0#64

inductive Slot where
  | x
  | t

def Slot.argument : Slot → Nat
  | .x => 256
  | .t => 352

def Slot.link : Slot → Nat
  | .x => 286
  | .t => 312

structure ABI (slot : Slot) (base : Addr) (root s : CPU) : Prop where
  pc : s.pc = subtractBase base
  sp : s.reg 2#5 = root.reg 2#5 - 720#64
  lhs : s.reg 10#5 = s.reg 2#5 + 576#64
  rhs : s.reg 11#5 = s.reg 2#5 + BitVec.ofNat 64 slot.argument
  output : s.reg 12#5 = s.reg 2#5
  link : s.reg 1#5 = base + BitVec.ofNat 64 slot.link

structure Input (base : Addr) (root s : CPU) (scope : BorrowScope) where
  baseAligned : base.toNat % 8 = 0
  frame : RootStack root s
  code : CallerText instructions (subtractBase base) 200 s
  suffix : s.mem.read16 (subtractBase base + 198#64) = 0x0001
  codeHeld : ∀ p, (codeRegion (subtractBase base)).Contains p → scope.protected p
  codeApart : (rootFrame root).Disjoint (codeRegion (subtractBase base))
  owned : ∀ p, (workArea root).Contains p → scope.exclusive p

theorem geometry {slot base root s} (a : ABI slot base root s) :
    fieldRegion (leftAddr s) = regionSlice (rootFrame root) 1856 32 ∧
      fieldRegion (rightAddr s) = regionSlice (rootFrame root) (1280 + slot.argument) 32 ∧
      fieldRegion (resultAddr s) = regionSlice (rootFrame root) 1280 32 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show 1856 = 1280 + 576 from rfl, slotSlice a.sp, fieldRegion, leftAddr, a.lhs]; rfl
  · rw [slotSlice a.sp, fieldRegion, rightAddr, a.rhs]; rfl
  · rw [show 1280 = 1280 + 0 from rfl, slotSlice a.sp 0 32, fieldRegion, resultAddr, a.output]
    simp only [Crypto.Ed25519.Verify.RISCV64.slot, BitVec.add_zero, show BitVec.ofNat 64 0 = 0#64 from rfl]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
def admit {slot base root s scope} (a : ABI slot base root s) (i : Input base root s scope) :
    Invocation (subtractBase base) := by
  have left := (geometry a).1
  have right := (geometry a).2.1
  have result := (geometry a).2.2
  have stackAligned : (s.reg 2#5).toNat % 16 = 0 := by
    rw [a.sp, BitVec.toNat_sub_of_le (by change 720 ≤ (root.reg 2#5).toNat; have := i.frame.enough; omega)]
    change ((root.reg 2#5).toNat - 720) % 16 = 0
    have := i.frame.aligned
    have := i.frame.enough
    omega
  let l := i.frame.slice 1856 32 (by decide) (by decide) (by decide)
  let r := i.frame.slice (1280 + slot.argument) 32 (by cases slot <;> decide) (by decide) (by cases slot <;> decide)
  let o := i.frame.slice 1280 32 (by decide) (by decide) (by decide)
  have inside {off p} (fit : off + 32 ≤ 2000) (h : (regionSlice (rootFrame root) off 32).Contains p) :
      (rootFrame root).Contains p := regionSlice_inside _ _ _ i.frame.ram.noWrap fit p h
  refine ⟨s, a.pc, i.code.loaded, Crypto.Poly1305.RISCV64.aligned_add _ _ i.baseAligned (by decide),
    stackAligned, ?_, ?_, ?_,
    by rw [a.link]; exact even_add (by have := i.baseAligned; omega) slot.link (by cases slot <;> decide),
    i.code.ram.noWrap, result.symm ▸ o.ram.noWrap, left.symm ▸ l.ram.noWrap, right.symm ▸ r.ram.noWrap, ?_, ?_,
    fun p h => i.codeApart p ⟨inside (by decide : 1280 + 32 ≤ 2000) (result ▸ h.1), h.2⟩,
    i.code.exec, fun p h => i.frame.writable p (inside (by decide : 1280 + 32 ≤ 2000) (result ▸ h)),
    fun p h => i.frame.readable p (inside (by decide : 1856 + 32 ≤ 2000) (left ▸ h)),
    fun p h => i.frame.readable p (inside (by cases slot <;> decide : 1280 + slot.argument + 32 ≤ 2000) (right ▸ h))⟩
  · change (fieldRegion (resultAddr s)).base.toNat % 8 = 0
    rw [result]
    exact o.aligned
  · change (fieldRegion (leftAddr s)).base.toNat % 8 = 0
    rw [left]
    exact l.aligned
  · change (fieldRegion (rightAddr s)).base.toNat % 8 = 0
    rw [right]
    exact r.aligned
  · rw [result, left]
    exact regionSlices_disjoint _ 1280 32 1856 32 i.frame.ram.noWrap (by decide) (by change _ ≤ 2000; decide)
  · rw [result, right]
    exact regionSlices_disjoint _ 1280 32 (1280 + slot.argument) 32 i.frame.ram.noWrap
      (by cases slot <;> decide) (by change _ ≤ 2000; cases slot <;> decide)

theorem contained {slot base root s scope} (a : ABI slot base root s) (i : Input base root s scope) :
    Contained (callScope (subtractBase base) (admit a i).cpu) scope := by
  obtain ⟨sourceA, sourceB, dest⟩ := geometry a
  have valid : (workArea root).Valid := by
    change ((rootFrame root).base + 0#64).toNat + 1888 ≤ 2^64
    simpa only [BitVec.add_zero] using
      (i.frame.ram.offset (by decide : 0 + 1888 ≤ 2000) (by decide)).noWrap
  have within {off p} (fit : off + 32 ≤ 1888) (h : (regionSlice (rootFrame root) off 32).Contains p) :
      scope.exclusive p := by
    apply i.owned p
    apply regionSlice_inside (workArea root) off 32 valid fit p
    simpa only [workArea, regionSlice, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using h
  have write (p : Addr) (h : (fieldRegion (resultAddr s)).Contains p) : scope.exclusive p :=
    within (by decide : 1280 + 32 ≤ 1888) (dest ▸ h)
  refine ⟨?_, write⟩
  intro p h
  change (callScope (subtractBase base) s).protected p at h
  rcases h with (code | ⟨left | right, _⟩) | store
  · exact i.codeHeld p code
  · exact .inr (within (by decide : 1856 + 32 ≤ 1888) (sourceA ▸ left))
  · exact .inr (within (by cases slot <;> decide : 1280 + slot.argument + 32 ≤ 1888) (sourceB ▸ right))
  · exact .inr (write p store)

private def packed (c : Array UInt8) : Bool :=
  c.size == (if ((c[1]!.toBitVec).append (c[0]!.toBitVec)).setWidth 2 = 3#2 then 4 else 2)

private theorem packedCode : instructions.all packed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
def placement {slot base root s scope} (a : ABI slot base root s) (i : Input base root s scope) :
    SubPlacement (subtractBase base) (admit a i) := by
  have left := (geometry a).1
  have right := (geometry a).2.1
  have dest := (geometry a).2.2
  have codeSize : byteLength instructions + 2 = 200 := by decide +kernel
  have holds (j : Nat) (h : j < 200) :
      (callScope (subtractBase base) s).protected (subtractBase base + BitVec.ofNat 64 j) :=
    .inl (.inl (caller_region_contains_offset (codeRegion (subtractBase base)) i.code.ram.noWrap j h))
  refine ⟨⟨codeSize.symm ▸ i.code.ram, ?_, ?_⟩, i.suffix, ?_, ?_⟩
  · rw [codeSize]
    exact i.code.exec
  · intro c h
    change c.size = (if ((c[1]!.toBitVec).append (c[0]!.toBitVec)).setWidth 2 = 3#2 then 4 else 2)
    exact beq_iff_eq.mp (List.all_eq_true.mp packedCode c h)
  · intro env tick cpu executable
    rw [codeSize] at executable ⊢
    exact (canExec_cells_eq _ _ _ _ (fun j hj => env.schedule.preserves tick cpu _ (holds j hj))).symm.trans executable
  · intro p h
    change (callScope (subtractBase base) s).protected p at h
    rcases h with (code | ⟨l | r, _⟩) | o
    · exact Crypto.Ed25519.Sign.RISCV64.Reduce.byteRAM i.code.ram code
    · exact Crypto.Ed25519.Sign.RISCV64.Reduce.byteRAM
        (i.frame.ram.offset (k := 1856) (size := 32) (by decide) (by decide)) (left ▸ l)
    · exact Crypto.Ed25519.Sign.RISCV64.Reduce.byteRAM
        (i.frame.ram.offset (k := 1280 + slot.argument) (size := 32) (by cases slot <;> decide) (by decide)) (right ▸ r)
    · change (fieldRegion (resultAddr s)).Contains p at o
      exact Crypto.Ed25519.Sign.RISCV64.Reduce.byteRAM
        (r := regionSlice (rootFrame root) 1280 32)
        (i.frame.ram.offset (k := 1280) (size := 32) (by decide) (by decide)) (dest ▸ o)

end Crypto.Ed25519.Verify.RISCV64.Subtract
