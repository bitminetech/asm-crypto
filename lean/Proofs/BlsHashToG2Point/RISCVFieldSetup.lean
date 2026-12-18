import Proofs.BlsHashToG2Point.Room
import Proofs.BlsFpFromBytes64.RISCVInvocation

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 660000

namespace Crypto.BlsHashToG2Point.RISCV64.Convert

open Crypto.RISCV64 (CPU Addr Memory)
open Crypto.Baseline (Region BorrowScope)
open Crypto.BlsFpSub.RISCV64 (readLimbs)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.P256.ModAdd.RISCV64.Linked (Loaded)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFpFromBytes64 (radixSquared radixCubed)
open Crypto.BlsFpFromBytes64.RISCV64

structure Setup (l : Layout) (k : Fin 4) (base : BitVec 64) (s : CPU) : Prop where
  room : Room l (s.reg 2) 336
  src : input s = l.area (.chunk k)
  dst : output s = l.area (.limb k)
  workCode : ∀ i, l.work.Disjoint (imageRegion base i)
  workTable : ∀ i, l.work.Disjoint (tableRegion base i)
  stackCode : ∀ i, (stack s).Disjoint (imageRegion base i)
  stackTable : ∀ i, (stack s).Disjoint (tableRegion base i)
  workRead : ∀ q, l.work.Contains q → s.mem.canRead q 1 = true
  workWrite : ∀ q, l.work.Contains q → s.mem.canWrite q 1 = true
  stackRead : ∀ q, (stack s).Contains q → s.mem.canRead q 1 = true
  stackWrite : ∀ q, (stack s).Contains q → s.mem.canWrite q 1 = true
  pc : s.pc = base
  baseAligned : base.toNat % 2 = 0
  loaded : ∀ (im : Image), Loaded im.bytes (im.address base) s.mem
  executable : ∀ (im : Image), s.mem.canExec (im.address base) (byteLength im.bytes + 2) = true
  codeValid : ∀ i, (imageRegion base i).Valid
  tableValid : ∀ t, (tableRegion base t).Valid
  readTable : ∀ t p, (tableRegion base t).Contains p → s.mem.canRead p 1 = true
  tableAligned : ∀ t, (tableRegion base t).base.toNat % 8 = 0
  stackAligned : (s.reg 2).toNat % 16 = 0
  returnAligned : (s.reg 1).toNat % 2 = 0
  mulModulus : readLimbs s.mem (tableRegion base .mulModulus).base = Crypto.BlsFpNeg.modulusWords
  mulInverse : s.mem.read64 ((tableRegion base .mulModulus).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  addModulus : readLimbs s.mem (tableRegion base .addModulus).base = Crypto.BlsFpNeg.modulusWords
  squaredValue : (readLimbs s.mem (tableRegion base .radixSquared).base).value = radixSquared
  cubedValue : (readLimbs s.mem (tableRegion base .radixCubed).base).value = radixCubed

variable {l : Layout} {k : Fin 4} {base : BitVec 64} {s : CPU}

def caller (h : Setup l k base s) : Caller base where
  cpu := s
  inputValid := by rw [h.src]; exact h.room.valid.area _
  outputValid := by rw [h.dst]; exact h.room.valid.area _
  stackValid := h.room.stack
  stackInput := by rw [h.src]; exact h.room.area _
  stackOutput := by rw [h.dst]; exact h.room.area _
  outputInput := by rw [h.dst,h.src]; exact h.room.valid.field_input k k
  stackCode := h.stackCode
  stackTable := h.stackTable
  outputCode := by rw [h.dst]; exact fun i => h.room.valid.area_outside (h.workCode i) _
  outputTable := by rw [h.dst]; exact fun i => h.room.valid.area_outside (h.workTable i) _
  outputAligned := by rw [h.dst]; exact h.room.valid.aligned _
  readInput := by rw [h.src]; exact fun q hit => h.workRead q (h.room.valid.inside _ _ hit)
  writeOutput := by rw [h.dst]; exact fun q hit => h.workWrite q (h.room.valid.inside _ _ hit)
  readStack := h.stackRead
  writeStack := h.stackWrite
  pc := h.pc
  baseAligned := h.baseAligned
  loaded := h.loaded
  executable := h.executable
  codeValid := h.codeValid
  tableValid := h.tableValid
  readTable := h.readTable
  tableAligned := h.tableAligned
  stackAligned := h.stackAligned
  returnAligned := h.returnAligned
  mulModulus := h.mulModulus
  mulInverse := h.mulInverse
  addModulus := h.addModulus
  squaredValue := h.squaredValue
  cubedValue := h.cubedValue

theorem addresses (h : Setup l k base s) :
    (input (caller h).cpu).base = l.addr (.chunk k) ∧ (output (caller h).cpu).base = l.addr (.limb k) := by
  change (input s).base = _ ∧ (output s).base = _
  rw [h.src,h.dst]
  exact ⟨rfl,rfl⟩

#print axioms addresses

end Crypto.BlsHashToG2Point.RISCV64.Convert
