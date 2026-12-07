import Proofs.SHA512Blocks.ARM64SeedFinalization

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.Baseline (Region)
open Crypto.Reference.SHA512Block (Word roundConstant)
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.SHA512Block.ARM64 (blockProgram)

def shortAddresses (base : Word) (s : Arm64.State) : Addresses :=
  ⟨s.readReg64 .x19, s.readReg64 .x21, base + BitVec.ofNat 64 (countLiteralOffset - finalOffset)⟩

def shortFrame (s : Arm64.State) : Region := ⟨s.sp - 640#64, 640⟩
def shortCode (base : Word) : Region := ⟨base + 240#64, 932⟩
def shortConstants (base : Word) : Region := ⟨base + 1176#64, 640⟩
def shortLink (base : Word) : Region := ⟨base + 168#64, 0⟩

structure ShortBorrow (base : Word) (s : Arm64.State) : Prop where
  geometry : EntryMemory (shortAddresses base s) 1#64 (shortFrame s)
    (shortCode base) (shortConstants base) (shortLink base)
  countRead : s.mem.canRead (shortAddresses base s).count 8 = true
  countValue : s.mem.read64 (shortAddresses base s).count = 1#64
  frameRead : ∀ i : Fin 80, s.mem.canRead ((shortFrame s).base + wordOffset i.val) 8 = true
  frameWrite : ∀ i : Fin 80, s.mem.canWrite ((shortFrame s).base + wordOffset i.val) 8 = true
  hashRead : ∀ i : Fin 8, s.mem.canRead ((shortAddresses base s).hash + wordOffset i.val) 8 = true
  hashWrite : ∀ i : Fin 8, s.mem.canWrite ((shortAddresses base s).hash + wordOffset i.val) 8 = true
  dataRead : ∀ j, j + 8 ≤ 128 → s.mem.canRead ((shortAddresses base s).data + BitVec.ofNat 64 j) 8 = true
  tableRead : ∀ i : Fin 80, s.mem.canRead ((shortConstants base).base + wordOffset i.val) 8 = true
  tableWords : ∀ i : Fin 80, s.mem.read64 ((shortConstants base).base + wordOffset i.val) = roundConstant i
  code : (blockProgram (shortCode base).base).CodeLoaded s.mem

set_option maxRecDepth 8192 in
theorem ShortBorrow.admits {base : Word} {s : Arm64.State}
    (rights : ShortBorrow base s) (pc : s.pc = base + 152#64) (live : s.status = .Running) :
    Subcall (shortEntry s) 1#64 := by
  let t := shortEntry s
  have view := shortEntry_effect s pc
  have addr : addresses t = shortAddresses base s := by
    change Addresses.mk (t.readReg64 .x0) (t.readReg64 .x1) (t.readReg64 .x2) = _
    rw [show t.readReg64 .x0 = _ from view.context, show t.readReg64 .x1 = _ from view.data,
      show t.readReg64 .x2 = _ from view.countPointer]
    rfl
  have frameEq : frame t = shortFrame s := by unfold frame shortFrame; rw [view.stack]
  have codeEq : ARM64.code t = shortCode base := by unfold ARM64.code shortCode; rw [view.target]; rfl
  have tableEq : constants t = shortConstants base := by
    unfold constants shortConstants
    rw [view.target, BitVec.add_assoc]
    rfl
  have linkEq : link t = shortLink base := by unfold link shortLink; rw [view.link]
  have mem : t.mem = s.mem := view.memory
  refine ⟨?_, ?_, ?_, ?_, ?_, view.status.trans live⟩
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
  · rw [show t.readReg64 .x2 = _ from view.countPointer, mem]
    exact rights.countRead
  · unfold ARM64.countValue
    rw [show t.readReg64 .x2 = _ from view.countPointer, mem]
    exact rights.countValue
  · rw [view.target, mem]
    exact rights.code

end Crypto.SHA512Blocks.ARM64.Caller
