import Proofs.BlsHashToG2Point.Room
import Proofs.BlsFpFromBytes64.ARMInvocation

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 660000

namespace Crypto.BlsHashToG2Point.ARM64.Convert

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Poly1305.ARM64 (routineImage)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.BlsFpFromBytes64 (radixSquared radixCubed)
open Crypto.BlsFpFromBytes64.ARM64

structure Setup (l : Layout) (k : Fin 4) (base : BitVec 64) (s : Arm64.State) : Prop where
  room : Room l (s.sp) 272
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
  live : s.status = .Running
  alignedPC : base.toNat % 4 = 0
  loaded : ∀ image, (imageAt base image).CodeLoaded s.mem
  codeValid : ∀ image, (imageRegion base image).Valid
  tableValid : ∀ table, (tableRegion base table).Valid
  tableRead : ∀ t p, (tableRegion base t).Contains p → s.mem.canRead p 1 = true
  alignedStack : s.spAligned = true
  alignedReturn : (s.readReg64 .lr).toNat % 4 = 0
  alignedTable : ∀ t, (tableRegion base t).base.toNat % 8 = 0
  mulModulus : readWords s.mem (tableRegion base .mulModulus).base = Crypto.BlsFpNeg.modulusWords
  mulInverse : s.mem.read64 ((tableRegion base .mulModulus).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  addModulus : readWords s.mem (tableRegion base .addModulus).base = Crypto.BlsFpNeg.modulusWords
  squaredValue : (readWords s.mem (tableRegion base .radixSquared).base).value = radixSquared
  cubedValue : (readWords s.mem (tableRegion base .radixCubed).base).value = radixCubed

variable {l : Layout} {k : Fin 4} {base : BitVec 64} {s : Arm64.State}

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
  alignedOutput := by rw [h.dst]; exact h.room.valid.aligned _
  inputRead := by rw [h.src]; exact fun q hit => h.workRead q (h.room.valid.inside _ _ hit)
  outputWrite := by rw [h.dst]; exact fun q hit => h.workWrite q (h.room.valid.inside _ _ hit)
  stackRead := h.stackRead
  stackWrite := h.stackWrite
  pc := h.pc
  live := h.live
  alignedPC := h.alignedPC
  loaded := h.loaded
  codeValid := h.codeValid
  tableValid := h.tableValid
  tableRead := h.tableRead
  alignedStack := h.alignedStack
  alignedReturn := h.alignedReturn
  alignedTable := h.alignedTable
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

end Crypto.BlsHashToG2Point.ARM64.Convert
