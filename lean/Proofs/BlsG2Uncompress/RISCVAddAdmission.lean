import Proofs.BlsG2Uncompress.RISCVAddCall
import Proofs.BlsG2Uncompress.RISCVCubeLink

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp2Add (Element)
open Crypto.BlsG2Uncompress.ARM64 (readMemoryBytes)

variable {base : Addr} {s t a b u v : CPU} {high : Bool} {events : List (List Access)}


open Crypto.BlsFp2AddStandard.RISCV64
open Crypto.BlsFpAdd.RISCV64.Standard (Readable)
open Crypto.BlsFpNeg (modulusWords modulus)
open Crypto.BlsFpSub.RISCV64 (readLimbs)
open Crypto.Baseline (Region)

structure AddPlacement (cpu : CPU) : Prop where
  placed : Placed cpu cpu
  codeExtent : ∀ id, (codeRegion cpu id).Valid
  alignedSP : (cpu.reg 2#5).toNat % 16 = 0
  stackNoWrap : 32 ≤ (cpu.reg 2#5).toNat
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
  tableFrozen : ∀ i < 48, let p := cpu.mem.perm ((constants cpu).base + BitVec.ofNat 64 i)
    (p.w && !p.x) = false
  twistFrozen : ∀ p, (right cpu).Contains p → ((cpu.mem.perm p).w && !(cpu.mem.perm p).x) = false
  literal : (readFp2 cpu.mem (right cpu).base).bytes = twist

theorem Stable.readable (stable : Stable s t) {r : Region} (grant : Readable r s.mem) :
    Readable r t.mem := ⟨grant.extent, fun p h => stable.keeps_read p 1 (grant.read p h)⟩

theorem add_canonical (r : Region) (ok : (readFp2 s.mem r.base).canonical) (hi : Bool) :
    (readLimbs s.mem (lane r hi).base).value < modulus := by
  cases hi
  · rw [laneLow]; exact ok.1
  · rw [laneHigh]; exact ok.2

theorem AddPlacement.twist_bytes (h : AddPlacement s) (same : SamePublic t s)
    (stable : Stable s t) : (readFp2 t.mem (right t).base).bytes = twist := by
  rw [same.b, Crypto.BlsFp6Neg.fp2_bytes_agree (base := (right s).base) t.mem s.mem h.rightReadable.extent
    (fun p hit => stable.readonly_cell p (h.twistFrozen p hit))]
  exact h.literal

theorem AddPlacement.advance (h : AddPlacement s) (same : SamePublic t s)
    (stable : Stable s t) :
    AddPlacement t := by
  have addr (r : ImageId) : r.addr t = r.addr s := by cases r <;> simp only [ImageId.addr, same.pc]
  have ext (r : ImageId) : codeRegion t r = codeRegion s r := by rw [codeRegion, codeRegion, addr]
  have pool : constants t = constants s := by rw [constants, constants, same.pc]
  have lhs : left t = left s := congrArg (fun p => Region.mk p 96) same.a
  have rhs : right t = right s := congrArg (fun p => Region.mk p 96) same.b
  have dst : destination t = destination s := congrArg (fun p => Region.mk p 96) same.out
  have stk : stack t = stack s := by simp only [stack, frameBase, same.sp]
  refine {
    placed := ?_
    codeExtent := fun id => by rw [ext]; exact h.codeExtent id
    alignedSP := by rw [same.sp]; exact h.alignedSP
    stackNoWrap := by rw [same.sp]; exact h.stackNoWrap
    linkAligned := by rw [same.link]; exact h.linkAligned
    alignedLeft := by rw [lhs]; exact h.alignedLeft
    alignedRight := by rw [rhs]; exact h.alignedRight
    alignedOut := by rw [dst]; exact h.alignedOut
    alignedTable := by rw [pool]; exact h.alignedTable
    leftReadable := by rw [lhs]; exact stable.readable h.leftReadable
    rightReadable := by rw [rhs]; exact stable.readable h.rightReadable
    tableReadable := by rw [pool]; exact stable.readable h.tableReadable
    stackReadable := by rw [stk]; exact stable.readable h.stackReadable
    outExtent := by rw [dst]; exact h.outExtent
    writeStack := by rw [stk]; exact fun p hit => stable.keeps_write p _ (h.writeStack p hit)
    writeOut := by rw [dst]; exact fun p hit => stable.keeps_write p _ (h.writeOut p hit)
    outSepLeft := by rw [dst, lhs]; exact h.outSepLeft
    outSepRight := by rw [dst, rhs]; exact h.outSepRight
    outSepCode := fun id => by rw [dst, ext]; exact h.outSepCode id
    outSepTable := by rw [dst, pool]; exact h.outSepTable
    stackSepLeft := by rw [stk, lhs]; exact h.stackSepLeft
    stackSepRight := by rw [stk, rhs]; exact h.stackSepRight
    stackSepCode := fun id => by rw [stk, ext]; exact h.stackSepCode id
    stackSepTable := by rw [stk, pool]; exact h.stackSepTable
    stackSepOut := by rw [stk, dst]; exact h.stackSepOut
    poolMatches := by rw [pool, ← h.poolMatches]; exact stable.readonly_limbs _ h.tableFrozen
    tableFrozen := by rw [pool, stable.permissions]; exact h.tableFrozen
    twistFrozen := by rw [rhs, stable.permissions]; exact h.twistFrozen
    literal := h.twist_bytes same stable }
  constructor
  · intro r
    rw [addr]
    exact (stable.keeps_executable_image (bytes := r.bytes) (imageBase := r.addr s)
      (h.placed.image r) (h.placed.exec r)).1
  · intro r
    rw [addr]
    exact stable.keeps_exec _ _ (h.placed.exec r)
  · intro r
    rw [addr]
    exact h.placed.even r

theorem AddPlacement.resources (h : AddPlacement s) (same : SamePublic t s)
    (stable : Stable s t) (pc : t.pc = base)
    (valid : (readFp2 t.mem (left t).base).canonical) :
    ∃ c : Resources base, c.cpu = t := by
  have a := h.advance same stable
  refine ⟨{
    cpu := t, pc := pc
    placed := a.placed
    codeExtent := a.codeExtent
    alignedSP := a.alignedSP
    stackNoWrap := a.stackNoWrap
    linkAligned := a.linkAligned
    alignedLeft := a.alignedLeft
    alignedRight := a.alignedRight
    alignedOut := a.alignedOut
    alignedTable := a.alignedTable
    leftReadable := a.leftReadable
    rightReadable := a.rightReadable
    tableReadable := a.tableReadable
    stackReadable := a.stackReadable
    outExtent := a.outExtent
    writeStack := a.writeStack
    writeOut := a.writeOut
    outSepLeft := a.outSepLeft
    outSepRight := a.outSepRight
    outSepCode := a.outSepCode
    outSepTable := a.outSepTable
    stackSepLeft := a.stackSepLeft
    stackSepRight := a.stackSepRight
    stackSepCode := a.stackSepCode
    stackSepTable := a.stackSepTable
    stackSepOut := a.stackSepOut
    poolMatches := a.poolMatches
    leftCanonical := add_canonical _ valid
    rightCanonical := add_canonical _ (coeffs_valid (a.literal)
      (by rw [twist_eq]; exact coordinate_valid _)) }, rfl⟩

#print axioms Stable.readable
#print axioms add_canonical
#print axioms AddPlacement.twist_bytes
#print axioms AddPlacement.advance
#print axioms AddPlacement.resources

end Crypto.BlsG2Uncompress.RISCV64
