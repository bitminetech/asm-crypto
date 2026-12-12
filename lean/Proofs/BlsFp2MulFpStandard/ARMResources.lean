import Proofs.Ed25519PublicKey.ARM64AddressGeometry
import Proofs.BlsFp2MulFpStandard.ARMLinked
import Proofs.BlsFp2MulFpStandard.EthLibAdapter
import Proofs.BlsFp2Add.MemoryFrame
import Proofs.HMACSHA256.RegionSlice

set_option maxHeartbeats 2500000
set_option maxRecDepth 10000

namespace Crypto.BlsFp2MulFpStandard.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFpNeg (Words modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions writeWords_perm)

def wrapperRegion (base : Word) : Region := ⟨base, 64⟩
def scalarRegion (base : Word) : Region := Crypto.BlsFpMul.ARM64.StandardCall.imageRegion (scalarBase base)
def pool (base : Word) : Region := Crypto.BlsFpMul.ARM64.StandardCall.modulusRegion (scalarBase base)
def frame (s : Arm64.State) : Region := ⟨s.sp - 48#64, 48⟩

def stack (s : Arm64.State) : Region := ⟨s.sp - 80#64, 80⟩
def childFrame (s : Arm64.State) : Region := ⟨s.sp - 80#64, 32⟩

def left (s : Arm64.State) : Region := ⟨s.readReg64 .x0, 96⟩
def right (s : Arm64.State) : Region := ⟨s.readReg64 .x1, 48⟩
def dst (s : Arm64.State) : Region := ⟨s.readReg64 .x2, 96⟩

def offset (hi : Bool) : Nat := if hi then 48 else 0
def lane (r : Region) (hi : Bool) : Region := regionSlice r (offset hi) 48

def scope (base : Word) (s : Arm64.State) : BorrowScope where
  shared p := (wrapperRegion base).Contains p ∨ (scalarRegion base).Contains p ∨ (pool base).Contains p ∨
    (left s).Contains p ∨ (right s).Contains p
  exclusive p := (stack s).Contains p ∨ (dst s).Contains p

structure Call (base : Word) where
  cpu : Arm64.State
  pc : cpu.pc = base
  live : cpu.status = .Running
  wrapperLoaded : (wrapper base).CodeLoaded cpu.mem
  scalarLoaded : (scalar base).CodeLoaded cpu.mem
  alignedCode : base.toNat % 4 = 0
  alignedReturn : (cpu.readReg64 .lr).toNat % 4 = 0
  alignedSP : cpu.spAligned = true
  alignedLeft : (left cpu).base.toNat % 8 = 0
  alignedRight : (right cpu).base.toNat % 8 = 0
  alignedOut : (dst cpu).base.toNat % 8 = 0
  alignedPool : (pool base).base.toNat % 8 = 0
  wrapperExtent : (wrapperRegion base).Valid
  scalarExtent : (scalarRegion base).Valid
  stackExtent : (stack cpu).Valid
  stackNoWrap : 80 ≤ cpu.sp.toNat
  leftExtent : (left cpu).Valid
  rightExtent : (right cpu).Valid
  dstExtent : (dst cpu).Valid
  poolExtent : (pool base).Valid
  outputLeft : (dst cpu).Disjoint (left cpu)
  outputRight : (dst cpu).Disjoint (right cpu)
  outputWrapper : (dst cpu).Disjoint (wrapperRegion base)
  outputScalar : (dst cpu).Disjoint (scalarRegion base)
  outputPool : (dst cpu).Disjoint (pool base)
  stackLeft : (stack cpu).Disjoint (left cpu)
  stackRight : (stack cpu).Disjoint (right cpu)
  stackDst : (stack cpu).Disjoint (dst cpu)
  stackWrapper : (stack cpu).Disjoint (wrapperRegion base)
  stackScalar : (stack cpu).Disjoint (scalarRegion base)
  stackPool : (stack cpu).Disjoint (pool base)
  readLeft : ∀ p, (left cpu).Contains p → cpu.mem.canRead p 1 = true
  readRight : ∀ p, (right cpu).Contains p → cpu.mem.canRead p 1 = true
  readPool : ∀ p, (pool base).Contains p → cpu.mem.canRead p 1 = true
  readFrame : ∀ p, (stack cpu).Contains p → cpu.mem.canRead p 1 = true
  writeFrame : ∀ p, (stack cpu).Contains p → cpu.mem.canWrite p 1 = true
  writeOut : ∀ p, (dst cpu).Contains p → cpu.mem.canWrite p 1 = true
  modulusMatches : readWords cpu.mem (pool base).base = modulusWords
  canonicalLeft : ∀ hi, (readWords cpu.mem (lane (left cpu) hi).base).value < modulus
  inverseMatches : cpu.mem.read64 ((pool base).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  canonicalRight : (readWords cpu.mem (right cpu).base).value < modulus

private theorem lane_fits (hi : Bool) : offset hi + 48 ≤ 96 := by cases hi <;> decide

theorem lane_valid {r : Region} (bytes : r.bytes = 96) (valid : r.Valid) (hi : Bool) :
    (lane r hi).Valid :=
  regionSlice_valid r _ _ valid (bytes.symm ▸ lane_fits hi)

theorem lane_member {r : Region} (bytes : r.bytes = 96) (valid : r.Valid)
    {hi : Bool} {p : Word} (inside : (lane r hi).Contains p) :
    r.Contains p :=
  regionSlice_inside r _ _ valid (bytes.symm ▸ lane_fits hi) p inside

theorem lane_aligned {r : Region} (aligned : r.base.toNat % 8 = 0) (hi : Bool) :
    (lane r hi).base.toNat % 8 = 0 := by
  cases hi <;> simp [lane, offset, regionSlice, BitVec.toNat_add, aligned, Nat.add_mod, Nat.mod_mod_of_dvd]

theorem lane_kept (m : Arm64.Memory) (written r : Region) (words : Nat → Word)
    (count : Nat) (fits : 8 * count ≤ written.bytes) (wValid : written.Valid)
    (rValid : r.Valid) (bytes : r.bytes = 96) (apart : written.Disjoint r) (hi : Bool) :
    readWords (Crypto.HMACSHA256.ARM64.writeWords m written.base words count) (lane r hi).base =
      readWords m (lane r hi).base :=
  Crypto.BlsFp2Add.read_words_after_disjoint_writes m written r words count fits
    wValid rValid apart (offset hi) (bytes.symm ▸ lane_fits hi)

structure Ready {base : Word} (c : Call base) (hi : Bool) (s : Arm64.State) : Prop where
  atChild : s.pc = scalarBase base
  loaded : (scalar base).CodeLoaded s.mem
  live : s.status = .Running
  a : s.readReg64 .x0 = (lane (left c.cpu) hi).base
  b : s.readReg64 .x1 = (right c.cpu).base
  out : s.readReg64 .x2 = (lane (dst c.cpu) hi).base
  stack : s.spAligned = true
  sp : s.sp = (frame c.cpu).base
  returnPC : (s.readReg64 .lr).toNat % 4 = 0
  perm : ∀ p, s.mem.perm p = c.cpu.mem.perm p
  readPerm : ∀ p, c.cpu.mem.canRead p 1 = true → s.mem.canRead p 1 = true
  valueA : readWords s.mem (lane (left c.cpu) hi).base = readWords c.cpu.mem (lane (left c.cpu) hi).base
  valueB : readWords s.mem (right c.cpu).base = readWords c.cpu.mem (right c.cpu).base
  poolMatches : readWords s.mem (pool base).base = modulusWords
  inverseMatches : s.mem.read64 ((pool base).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

theorem writable {s t : Arm64.State} (perm : ∀ p, t.mem.perm p = s.mem.perm p)
    (p : Word) : t.mem.canWrite p 1 = s.mem.canWrite p 1 := by
  simp [Arm64.Memory.canWrite, Arm64.Memory.allPerm, perm]

theorem frame_slice (s : Arm64.State) : frame s = regionSlice (stack s) 32 48 := by
  simp [frame, stack, regionSlice, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem child_slice (s : Arm64.State) : childFrame s = regionSlice (stack s) 0 32 := by
  simp [childFrame, stack, regionSlice]

theorem frame_valid {base : Word} (c : Call base) : (frame c.cpu).Valid := by
  rw [frame_slice]
  exact regionSlice_valid _ _ _ c.stackExtent (by simp [stack])

theorem child_valid {base : Word} (c : Call base) : (childFrame c.cpu).Valid := by
  rw [child_slice]
  exact regionSlice_valid _ _ _ c.stackExtent (by simp [stack])

theorem frame_inside {base : Word} (c : Call base) {p : Word}
    (h : (frame c.cpu).Contains p) : (stack c.cpu).Contains p := by
  rw [frame_slice] at h
  exact regionSlice_inside _ _ _ c.stackExtent (by simp [stack]) p h

theorem child_inside {base : Word} (c : Call base) {p : Word}
    (h : (childFrame c.cpu).Contains p) : (stack c.cpu).Contains p := by
  rw [child_slice] at h
  exact regionSlice_inside _ _ _ c.stackExtent (by simp [stack]) p h

theorem child_disjoint_frame {base : Word} (c : Call base) :
    (childFrame c.cpu).Disjoint (frame c.cpu) := by
  rw [child_slice, frame_slice]
  exact Crypto.HMACSHA256.regionSlices_disjoint (stack c.cpu) 0 32 32 48 c.stackExtent
    (by decide) (by simp [stack])

open Crypto.BlsFpMul.ARM64 (frameAddress tableInput)

theorem child_stack {base : Word} {c : Call base} {hi : Bool} {s : Arm64.State}
    (h : Ready c hi s) : Crypto.BlsFpMul.ARM64.StandardCall.stackRegion s = childFrame c.cpu := by
  simp [Crypto.BlsFpMul.ARM64.StandardCall.stackRegion, frameAddress, h.sp, frame, childFrame,
    BitVec.sub_eq_add_neg, BitVec.add_assoc]

def childCall {base : Word} {c : Call base} {hi : Bool} {s : Arm64.State}
    (h : Ready c hi s) : Crypto.BlsFpMul.ARM64.StandardCall.Call (scalarBase base) := by
  let a := lane (left c.cpu) hi
  let out := lane (dst c.cpu) hi
  have subA : ∀ p, a.Contains p → (left c.cpu).Contains p := fun _ => lane_member rfl c.leftExtent
  have subOut : ∀ p, out.Contains p → (dst c.cpu).Contains p := fun _ => lane_member rfl c.dstExtent
  have childIn : ∀ p, (Crypto.BlsFpMul.ARM64.StandardCall.stackRegion s).Contains p →
      (stack c.cpu).Contains p := by
    rw [child_stack h]
    exact fun _ => child_inside c
  have fieldA : (Crypto.BlsFpMul.ARM64.StandardCall.fieldRegion
      (Crypto.BlsFpMul.ARM64.StandardCall.leftAddr s)) = a := by
    simp [Crypto.BlsFpMul.ARM64.StandardCall.fieldRegion, Crypto.BlsFpMul.ARM64.StandardCall.leftAddr,
      h.a, a, lane, regionSlice]
  have fieldB : (Crypto.BlsFpMul.ARM64.StandardCall.fieldRegion
      (Crypto.BlsFpMul.ARM64.StandardCall.rightAddr s)) = right c.cpu := by
    simp [Crypto.BlsFpMul.ARM64.StandardCall.fieldRegion, Crypto.BlsFpMul.ARM64.StandardCall.rightAddr,
      h.b, right]
  have fieldOut : (Crypto.BlsFpMul.ARM64.StandardCall.fieldRegion
      (Crypto.BlsFpMul.ARM64.StandardCall.resultAddr s)) = out := by
    simp [Crypto.BlsFpMul.ARM64.StandardCall.fieldRegion, Crypto.BlsFpMul.ARM64.StandardCall.resultAddr,
      h.out, out, lane, regionSlice]
  refine {
    cpu := s, pc := h.atChild, live := h.live, codeLoaded := h.loaded, codeExtent := c.scalarExtent,
    constantsExtent := c.poolExtent, constantsMatch := h.poolMatches, inverseMatch := h.inverseMatches,
    alignedReturn := h.returnPC, readConstants := fun p hp => h.readPerm p (c.readPool p hp),
    valid := ?_, resultExtent := ?_, leftExtent := ?_, rightExtent := ?_, stackExtent := ?_,
    codeDisjoint := ?_, constantsDisjoint := ?_, leftDisjoint := ?_, rightDisjoint := ?_,
    stackCode := ?_, stackConstants := ?_, stackLeft := ?_, stackRight := ?_, stackOutput := ?_,
    alignedResult := ?_, alignedLeft := ?_, alignedRight := ?_, alignedStack := ?_,
    readLeft := ?_, readRight := ?_, writeResult := ?_, readStack := ?_, writeStack := ?_ }
  · change (readWords s.mem (s.readReg64 .x1)).value < modulus
    rw [h.b, h.valueB]
    exact c.canonicalRight
  · rw [fieldOut]; exact lane_valid rfl c.dstExtent hi
  · rw [fieldA]; exact lane_valid rfl c.leftExtent hi
  · rw [fieldB]; exact c.rightExtent
  · rw [child_stack h]; exact child_valid c
  · rw [fieldOut]; exact fun p hits => c.outputScalar p ⟨subOut p hits.1, hits.2⟩
  · rw [fieldOut]; exact fun p hits => c.outputPool p ⟨subOut p hits.1, hits.2⟩
  · rw [fieldOut, fieldA]; exact fun p hits => c.outputLeft p ⟨subOut p hits.1, subA p hits.2⟩
  · rw [fieldOut, fieldB]; exact fun p hits => c.outputRight p ⟨subOut p hits.1, hits.2⟩
  · exact fun p hits => c.stackScalar p ⟨childIn p hits.1, hits.2⟩
  · exact fun p hits => c.stackPool p ⟨childIn p hits.1, hits.2⟩
  · rw [fieldA]; exact fun p hits => c.stackLeft p ⟨childIn p hits.1, subA p hits.2⟩
  · rw [fieldB]; exact fun p hits => c.stackRight p ⟨childIn p hits.1, hits.2⟩
  · rw [fieldOut]; exact fun p hits => c.stackDst p ⟨childIn p hits.1, subOut p hits.2⟩
  · change (s.readReg64 .x2).toNat % 8 = 0
    rw [h.out]; exact lane_aligned c.alignedOut hi
  · change (s.readReg64 .x0).toNat % 8 = 0
    rw [h.a]; exact lane_aligned c.alignedLeft hi
  · change (s.readReg64 .x1).toNat % 8 = 0
    rw [h.b]; exact c.alignedRight
  · have align := beq_iff_eq.mp h.stack
    change s.sp &&& 15#64 = 0#64 at align
    have bound : 32 ≤ s.sp.toNat := by
      rw [h.sp]
      change 32 ≤ (c.cpu.sp - 48#64).toNat
      have fitting : (48#64) ≤ c.cpu.sp := BitVec.le_def.mpr (Nat.le_trans (by decide) c.stackNoWrap)
      rw [BitVec.toNat_sub_of_le fitting]
      have := c.stackNoWrap
      change 32 ≤ c.cpu.sp.toNat - 48
      omega
    exact Crypto.Ed25519.PublicKey.ARM64.subAligned s.sp 32 bound (by decide) align
  · rw [fieldA]; exact fun p hp => h.readPerm p (c.readLeft p (subA p hp))
  · rw [fieldB]; exact fun p hp => h.readPerm p (c.readRight p hp)
  · rw [fieldOut]; exact fun p hp => (writable h.perm p).trans (c.writeOut p (subOut p hp))
  · exact fun p hp => h.readPerm p (c.readFrame p (childIn p hp))
  · exact fun p hp => (writable h.perm p).trans (c.writeFrame p (childIn p hp))

end Crypto.BlsFp2MulFpStandard.ARM64
