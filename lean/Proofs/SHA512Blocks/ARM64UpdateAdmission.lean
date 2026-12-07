import Proofs.SHA512Blocks.ARM64UpdateDispatch
import Proofs.SHA512Blocks.ARM64Subcall

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.Baseline (Region)
open Crypto.Reference.SHA512Block (Word roundConstant)
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.SHA512Block.ARM64 (blockProgram)

def fullAddresses (s : Arm64.State) : Addresses :=
  ⟨s.readReg64 .x19, s.readReg64 .x20, s.sp + 96#64⟩
def fullFrame (s : Arm64.State) : Region := ⟨s.sp - 640#64, 640⟩
def fullCode (base : Word) : Region := ⟨base + 544#64, 932⟩
def fullConstants (base : Word) : Region := ⟨base + 1480#64, 640⟩
def fullLink (base : Word) : Region := ⟨base + 180#64, 0⟩

def countStored (s : Arm64.State) :=
  s.mem.write64 (fullAddresses s).count (s.readReg64 .x2)

structure FullBorrow (base : Word) (s : Arm64.State) : Prop where
  geometry : EntryMemory (fullAddresses s) (s.readReg64 .x2) (fullFrame s)
    (fullCode base) (fullConstants base) (fullLink base)
  countRead : (countStored s).canRead (fullAddresses s).count 8 = true
  frameRead : ∀ i : Fin 80, (countStored s).canRead ((fullFrame s).base + wordOffset i.val) 8 = true
  frameWrite : ∀ i : Fin 80, (countStored s).canWrite ((fullFrame s).base + wordOffset i.val) 8 = true
  hashRead : ∀ i : Fin 8, (countStored s).canRead ((fullAddresses s).hash + wordOffset i.val) 8 = true
  hashWrite : ∀ i : Fin 8, (countStored s).canWrite ((fullAddresses s).hash + wordOffset i.val) 8 = true
  dataRead : ∀ j, j + 8 ≤ 128 * (s.readReg64 .x2).toNat →
    (countStored s).canRead ((fullAddresses s).data + BitVec.ofNat 64 j) 8 = true
  tableRead : ∀ i : Fin 80, (countStored s).canRead ((fullConstants base).base + wordOffset i.val) 8 = true
  tableWords : ∀ i : Fin 80, (countStored s).read64 ((fullConstants base).base + wordOffset i.val) = roundConstant i
  text : (blockProgram (fullCode base).base).CodeLoaded (countStored s)

set_option maxRecDepth 8192 in
theorem FullBorrow.admits {base : Word} {s : Arm64.State} (rights : FullBorrow base s)
    (pc : s.pc = base + 156#64) (live : s.status = .Running) (aligned : s.spAligned = true)
    (writable : s.mem.canWrite (s.sp + 96#64) 8 = true) : Subcall (fullEntry s) (s.readReg64 .x2) := by
  let t := fullEntry s
  have view := direct_effect s pc aligned writable
  have addr : addresses t = fullAddresses s := by
    change Addresses.mk (t.readReg64 .x0) (t.readReg64 .x1) (t.readReg64 .x2) = _
    rw [show t.readReg64 .x0 = _ from view.context, show t.readReg64 .x1 = _ from view.data,
      show t.readReg64 .x2 = _ from view.pointer]
    rfl
  have frameEq : frame t = fullFrame s := by unfold frame fullFrame; rw [view.stack]
  have codeEq : ARM64.code t = fullCode base := by unfold ARM64.code fullCode; rw [view.target]
  have tableEq : constants t = fullConstants base := by unfold constants fullConstants; rw [view.target, BitVec.add_assoc]; rfl
  have linkEq : link t = fullLink base := by unfold link fullLink; rw [view.link]
  have mem : t.mem = countStored s := view.memory
  refine ⟨?_, ?_, ?_, view.count, ?_, view.status.trans live⟩
  · rw [addr, frameEq, codeEq, tableEq, linkEq]
    exact EntryRanges.ofAligned rights.geometry
  · constructor
    · intro i
      rw [frameEq, mem]
      exact rights.frameRead i
    · intro i
      rw [frameEq, mem]
      exact rights.frameWrite i
    · intro i
      rw [addr, mem]
      exact rights.hashRead i
    · intro i
      rw [addr, mem]
      exact rights.hashWrite i
    · intro j bound
      rw [addr, mem]
      exact rights.dataRead j bound
    · intro i
      rw [tableEq, mem]
      exact rights.tableRead i
    · intro i
      rw [tableEq, mem]
      exact rights.tableWords i
    · intro i
      exact (snapshot_data _ _ i).symm
  · rw [show t.readReg64 .x2 = _ from view.pointer, mem]
    exact rights.countRead
  · rw [view.target, mem]
    exact rights.text

end Crypto.SHA512Blocks.ARM64.Caller
