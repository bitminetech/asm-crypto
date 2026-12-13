import Proofs.BlsFp6SubStandard.RISCVSchedule
import Proofs.BlsFp2SubStandard.RISCVResources
import Proofs.BlsFp12Mul.ARMBorrowView
import Proofs.HMACSHA256.RegionSlice

namespace Crypto.BlsFp6SubStandard.RISCV64

open Crypto.Baseline
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64 (CPU Addr Memory Access Width MemorySchedule)
open Crypto.RISCV64.SailPort (Machine ScalarBoard StateAgrees RAMWindow)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpSub.RISCV64 (readLimbs)
open Crypto.BlsFp2Add.RISCV64 (ReadWindow WriteWindow)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read caller_region_write allPerm_true_iff)
open Crypto.BlsFpSub.RISCV64.Standard (Readable)
open Crypto.P256.ModAdd.RISCV64.Linked (Loaded)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem restricted_read8 restricted_read64 restricted_exec restricted_scope)
open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)

set_option maxRecDepth 10000

def codeRegion (s : CPU) (id : ImageId) : Region :=
  ⟨id.addr s, byteLength id.bytes + 2⟩

def left (s : CPU) : Region := ⟨s.reg 10#5, 288⟩
def right (s : CPU) : Region := ⟨s.reg 11#5, 288⟩
def destination (s : CPU) : Region := ⟨s.reg 12#5, 288⟩
def stack (s : CPU) : Region := ⟨s.reg 2#5 - 64#64, 64⟩
def lower (s : CPU) := regionSlice (stack s) 0 32
def upper (s : CPU) := regionSlice (stack s) 32 32
def constants (s : CPU) : Region :=
  Crypto.BlsFpSub.RISCV64.Standard.modulusRegion
    (Crypto.BlsFp2SubStandard.RISCV64.childBase (childBase s.pc))

def offset (i : Fin 3) : Nat := 96 * i.val
def lane (r : Region) (i : Fin 3) : Region := regionSlice r (offset i) 96

theorem lane_fits (i : Fin 3) : offset i + 96 ≤ 288 := by
  have := i.isLt
  unfold offset
  omega

theorem lane_valid {r : Region} (h : r.bytes = 288) (v : r.Valid) (i : Fin 3) : (lane r i).Valid :=
  regionSlice_valid r _ _ v (h.symm ▸ lane_fits i)

theorem lane_inside {r : Region} (h : r.bytes = 288) (v : r.Valid) (i : Fin 3) {p : Addr} :
    (lane r i).Contains p → r.Contains p :=
  regionSlice_inside _ _ _ v (h.symm ▸ lane_fits i) p

theorem lane_aligned {r : Region} (h : r.base.toNat % 8 = 0) (i : Fin 3) : (lane r i).base.toNat % 8 = 0 := by
  simp [lane, offset, regionSlice, BitVec.toNat_add, h, Nat.add_mod, Nat.mul_mod, Nat.mod_mod_of_dvd]

def coefficient (r : Region) (i : Fin 3) (hi : Bool) :=
  Crypto.BlsFp2SubStandard.RISCV64.lane (lane r i) hi

def scope (s : CPU) : BorrowScope where
  shared p := (codeRegion s .caller).Contains p ∨
    (codeRegion s (.child .caller)).Contains p ∨ (codeRegion s (.child .fpSub)).Contains p ∨
    (constants s).Contains p ∨ (left s).Contains p ∨ (right s).Contains p
  exclusive p := (stack s).Contains p ∨ (destination s).Contains p

structure Resources (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  placed : Placed cpu cpu
  codeExtent : ∀ id, (codeRegion cpu id).Valid
  alignedSP : (cpu.reg 2#5).toNat % 16 = 0
  stackNoWrap : 64 ≤ (cpu.reg 2#5).toNat
  linkAligned : (cpu.reg 1#5).toNat % 2 = 0
  alignedLeft : (left cpu).base.toNat % 8 = 0
  alignedRight : (right cpu).base.toNat % 8 = 0
  alignedOut : (destination cpu).base.toNat % 8 = 0
  alignedTable : (constants cpu).base.toNat % 8 = 0
  leftReadable : Readable (left cpu) cpu.mem
  rightReadable : Readable (right cpu) cpu.mem
  tableReadable : Readable (constants cpu) cpu.mem
  stackReadable : Readable (stack cpu) cpu.mem
  outExtent : (destination cpu).Valid
  writeStack : ∀ p, (stack cpu).Contains p → cpu.mem.canWrite p 1 = true
  writeOut : ∀ p, (destination cpu).Contains p → cpu.mem.canWrite p 1 = true
  outSepLeft : (destination cpu).Disjoint (left cpu)
  outSepRight : (destination cpu).Disjoint (right cpu)
  outSepCode : ∀ id, (destination cpu).Disjoint (codeRegion cpu id)
  outSepTable : (destination cpu).Disjoint (constants cpu)
  stackSepLeft : (stack cpu).Disjoint (left cpu)
  stackSepRight : (stack cpu).Disjoint (right cpu)
  stackSepCode : ∀ id, (stack cpu).Disjoint (codeRegion cpu id)
  stackSepTable : (stack cpu).Disjoint (constants cpu)
  stackSepOut : (stack cpu).Disjoint (destination cpu)
  poolMatches : readLimbs cpu.mem (constants cpu).base = modulusWords
  leftCanonical : ∀ i hi, (readLimbs cpu.mem (coefficient (left cpu) i hi).base).value < modulus
  rightCanonical : ∀ i hi, (readLimbs cpu.mem (coefficient (right cpu) i hi).base).value < modulus

structure Call (base : Addr) extends Resources base where
  machine : Machine
  board : ScalarBoard machine
  agreement : StateAgrees machine cpu
  codeRAM : ∀ id : ImageId, RAMWindow (id.addr cpu) (byteLength id.bytes + 2)
  dataRAM : ∀ p, (scope cpu).protected p → RAMWindow p 1

structure Environment {base : Addr} (c : Call base) where
  schedule : MemorySchedule (scope c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick s, EnvironmentAccess (scope c.cpu) (event tick s)

theorem codeHeld {base : Addr} (c : Resources base) : HoldsImage c.cpu (scope c.cpu) := by
  refine ⟨?_⟩
  intro id j fit
  have h := caller_region_contains_offset _ (c.codeExtent id) j fit
  cases id with
  | caller => exact .inl (.inl h)
  | child image =>
    cases image with
    | caller => exact .inl (.inr (.inl h))
    | fpSub => exact .inl (.inr (.inr (.inl h)))

theorem outer_placement {base : Addr} (c : Call base) : SailPlacement c.cpu (scope c.cpu) :=
  ⟨codeHeld c.toResources, c.codeRAM, c.dataRAM⟩

theorem read_grant {m : Crypto.RISCV64.Memory} {r : Region} (reading : Readable r m)
    (aligned : r.base.toNat % 8 = 0) : ReadWindow r m := by
  intro off offsetAligned fits
  simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
  refine ⟨?_, caller_region_read _ _ reading.extent reading.read off 8 fits⟩
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem write_grant {m : Crypto.RISCV64.Memory} {r : Region} (valid : r.Valid)
    (writing : ∀ p, r.Contains p → m.canWrite p 1 = true) (aligned : r.base.toNat % 8 = 0) :
    WriteWindow r m := by
  intro off offsetAligned fits
  simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
  refine ⟨?_, caller_region_write _ _ valid writing off 8 fits⟩
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem alignedFrame {base : Addr} (c : Resources base) : (stack c.cpu).base.toNat % 16 = 0 := by
  change (c.cpu.reg 2#5 - 64#64).toNat % 16 = 0
  have le : 64#64 ≤ c.cpu.reg 2#5 := BitVec.le_def.mpr (show (64#64).toNat ≤ (c.cpu.reg 2#5).toNat from c.stackNoWrap)
  rw [BitVec.toNat_sub_of_le le]
  have align := c.alignedSP
  have fit := c.stackNoWrap
  change ((c.cpu.reg 2#5).toNat - 64) % 16 = 0
  omega

end Crypto.BlsFp6SubStandard.RISCV64
