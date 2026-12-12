import Proofs.BlsFp2MulNrStandard.ARMLinked
import Proofs.BlsFp2MulNrStandard.EthLibAdapter
import Proofs.BlsFp2Add.MemoryFrame
import Proofs.HMACSHA256.RegionSlice

set_option maxHeartbeats 2500000
set_option maxRecDepth 10000

namespace Crypto.BlsFp2MulNrStandard.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFpNeg (Words modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions writeWords_perm)

def wrapperRegion (base : Word) : Region := ⟨base, 72⟩
def scalarRegion (base : Word) (hi : Bool) : Region :=
  if hi then Crypto.BlsFpAdd.ARM64.Standard.imageRegion (scalarBase base true)
  else Crypto.BlsFpSub.ARM64.Standard.imageRegion (scalarBase base false)
def pool (base : Word) (hi : Bool) : Region :=
  if hi then Crypto.BlsFpAdd.ARM64.Standard.modulusRegion (scalarBase base true)
  else Crypto.BlsFpSub.ARM64.Standard.modulusRegion (scalarBase base false)
def frame (s : Arm64.State) : Region := ⟨s.sp - 48#64, 48⟩

def left (s : Arm64.State) : Region := ⟨s.readReg64 .x0, 96⟩
abbrev right := left
def dst (s : Arm64.State) : Region := ⟨s.readReg64 .x1, 96⟩

def offset (hi : Bool) : Nat := if hi then 48 else 0
def lane (r : Region) (hi : Bool) : Region := regionSlice r (offset hi) 48

def scope (base : Word) (s : Arm64.State) : BorrowScope where
  shared p := (wrapperRegion base).Contains p ∨ (∃ hi, (scalarRegion base hi).Contains p) ∨ (∃ hi, (pool base hi).Contains p) ∨
    (left s).Contains p ∨ (right s).Contains p
  exclusive p := (frame s).Contains p ∨ (dst s).Contains p

structure Call (base : Word) where
  cpu : Arm64.State
  pc : cpu.pc = base
  live : cpu.status = .Running
  wrapperLoaded : (wrapper base).CodeLoaded cpu.mem
  scalarLoaded : ∀ hi, (scalar base hi).CodeLoaded cpu.mem
  alignedCode : base.toNat % 4 = 0
  alignedReturn : (cpu.readReg64 .lr).toNat % 4 = 0
  alignedSP : cpu.spAligned = true
  alignedLeft : (left cpu).base.toNat % 8 = 0
  alignedRight : (right cpu).base.toNat % 8 = 0
  alignedOut : (dst cpu).base.toNat % 8 = 0
  alignedPool : ∀ hi, (pool base hi).base.toNat % 8 = 0
  wrapperExtent : (wrapperRegion base).Valid
  scalarExtent : ∀ hi, (scalarRegion base hi).Valid
  stackExtent : (frame cpu).Valid
  stackNoWrap : 48 ≤ cpu.sp.toNat
  leftExtent : (left cpu).Valid
  rightExtent : (right cpu).Valid
  dstExtent : (dst cpu).Valid
  poolExtent : ∀ hi, (pool base hi).Valid
  outputLeft : (dst cpu).Disjoint (left cpu)
  outputRight : (dst cpu).Disjoint (right cpu)
  outputWrapper : (dst cpu).Disjoint (wrapperRegion base)
  outputScalar : ∀ hi, (dst cpu).Disjoint (scalarRegion base hi)
  outputPool : ∀ hi, (dst cpu).Disjoint (pool base hi)
  stackLeft : (frame cpu).Disjoint (left cpu)
  stackRight : (frame cpu).Disjoint (right cpu)
  stackDst : (frame cpu).Disjoint (dst cpu)
  stackWrapper : (frame cpu).Disjoint (wrapperRegion base)
  stackScalar : ∀ hi, (frame cpu).Disjoint (scalarRegion base hi)
  stackPool : ∀ hi, (frame cpu).Disjoint (pool base hi)
  readLeft : ∀ p, (left cpu).Contains p → cpu.mem.canRead p 1 = true
  readRight : ∀ p, (right cpu).Contains p → cpu.mem.canRead p 1 = true
  readPool : ∀ hi p, (pool base hi).Contains p → cpu.mem.canRead p 1 = true
  readFrame : ∀ p, (frame cpu).Contains p → cpu.mem.canRead p 1 = true
  writeFrame : ∀ p, (frame cpu).Contains p → cpu.mem.canWrite p 1 = true
  writeOut : ∀ p, (dst cpu).Contains p → cpu.mem.canWrite p 1 = true
  modulusMatches : ∀ hi, readWords cpu.mem (pool base hi).base = modulusWords
  canonicalLeft : ∀ hi, (readWords cpu.mem (lane (left cpu) hi).base).value < modulus
  canonicalRight : ∀ hi, (readWords cpu.mem (lane (right cpu) hi).base).value < modulus

def answer (s : Arm64.State) (hi : Bool) : Words :=
  let a := readWords s.mem (lane (left s) false).base
  let b := readWords s.mem (lane (left s) true).base
  if hi then Crypto.BlsFpAdd.addResidues a b else Crypto.BlsFpSub.subtractResidues a b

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
  atChild : s.pc = scalarBase base hi
  loaded : (scalar base hi).CodeLoaded s.mem
  live : s.status = .Running
  a : s.readReg64 .x0 = (lane (left c.cpu) false).base
  b : s.readReg64 .x1 = (lane (right c.cpu) true).base
  out : s.readReg64 .x2 = (lane (dst c.cpu) hi).base
  stack : s.spAligned = true
  returnPC : (s.readReg64 .lr).toNat % 4 = 0
  perm : ∀ p, s.mem.perm p = c.cpu.mem.perm p
  readPerm : ∀ p, c.cpu.mem.canRead p 1 = true → s.mem.canRead p 1 = true
  valueA : readWords s.mem (lane (left c.cpu) false).base = readWords c.cpu.mem (lane (left c.cpu) false).base
  valueB : readWords s.mem (lane (right c.cpu) true).base = readWords c.cpu.mem (lane (right c.cpu) true).base
  poolMatches : ∀ laneIndex, readWords s.mem (pool base laneIndex).base = modulusWords

theorem writable {s t : Arm64.State} (perm : ∀ p, t.mem.perm p = s.mem.perm p)
    (p : Word) : t.mem.canWrite p 1 = s.mem.canWrite p 1 := by
  simp [Arm64.Memory.canWrite, Arm64.Memory.allPerm, perm]

def subCall {base : Word} {c : Call base} {s : Arm64.State}
    (h : Ready c false s) : Crypto.BlsFpSub.ARM64.Standard.Caller (scalarBase base false) := by
  let a := lane (left c.cpu) false
  let b := lane (right c.cpu) true
  let out := lane (dst c.cpu) false
  have subA : ∀ p, a.Contains p → (left c.cpu).Contains p := fun _ => lane_member rfl c.leftExtent
  have subB : ∀ p, b.Contains p → (right c.cpu).Contains p := fun _ => lane_member rfl c.rightExtent
  have subOut : ∀ p, out.Contains p → (dst c.cpu).Contains p := fun _ => lane_member rfl c.dstExtent
  refine {
    cpu := s, pc := h.atChild, live := h.live, standardCode := h.loaded, codeExtent := c.scalarExtent false,
    constantsExtent := c.poolExtent false, constantsMatch := h.poolMatches false, leftValid := ?_, rightValid := ?_,
    resultExtent := ?_, leftExtent := ?_, rightExtent := ?_, resultLeftDisjoint := ?_, resultRightDisjoint := ?_,
    codeDisjoint := ?_, constantsDisjoint := ?_, alignedResult := ?_, alignedLeft := ?_, alignedRight := ?_,
    alignedConstants := c.alignedPool false, alignedStack := h.stack, alignedReturn := h.returnPC,
    readLeft := ?_, readRight := ?_, readConstants := ?_, writeResult := ?_ }
  · change (readWords s.mem (s.readReg64 .x0)).value < modulus
    rw [h.a, h.valueA]
    exact c.canonicalLeft false
  · change (readWords s.mem (s.readReg64 .x1)).value < modulus
    rw [h.b, h.valueB]
    exact c.canonicalRight true
  · change (Region.mk (s.readReg64 .x2) 48).Valid
    rw [h.out]
    exact lane_valid rfl c.dstExtent false
  · change (Region.mk (s.readReg64 .x0) 48).Valid
    rw [h.a]
    exact lane_valid rfl c.leftExtent false
  · change (Region.mk (s.readReg64 .x1) 48).Valid
    rw [h.b]
    exact lane_valid rfl c.rightExtent true
  · change (Region.mk (s.readReg64 .x2) 48).Disjoint (Region.mk (s.readReg64 .x0) 48)
    rw [h.out, h.a]
    exact fun p hits => c.outputLeft p ⟨subOut p hits.1, subA p hits.2⟩
  · change (Region.mk (s.readReg64 .x2) 48).Disjoint (Region.mk (s.readReg64 .x1) 48)
    rw [h.out, h.b]
    exact fun p hits => c.outputRight p ⟨subOut p hits.1, subB p hits.2⟩
  · change (Region.mk (s.readReg64 .x2) 48).Disjoint (scalarRegion base false)
    rw [h.out]
    exact fun p hits => c.outputScalar false p ⟨subOut p hits.1, hits.2⟩
  · change (Region.mk (s.readReg64 .x2) 48).Disjoint (pool base false)
    rw [h.out]
    exact fun p hits => c.outputPool false p ⟨subOut p hits.1, hits.2⟩
  · change (s.readReg64 .x2).toNat % 8 = 0
    rw [h.out]
    exact lane_aligned c.alignedOut false
  · change (s.readReg64 .x0).toNat % 8 = 0
    rw [h.a]
    exact lane_aligned c.alignedLeft false
  · change (s.readReg64 .x1).toNat % 8 = 0
    rw [h.b]
    exact lane_aligned c.alignedRight true
  · intro p hit
    change (Region.mk (s.readReg64 .x0) 48).Contains p at hit
    rw [h.a] at hit
    exact h.readPerm p (c.readLeft p (subA p hit))
  · intro p hit
    change (Region.mk (s.readReg64 .x1) 48).Contains p at hit
    rw [h.b] at hit
    exact h.readPerm p (c.readRight p (subB p hit))
  · intro p hit
    exact h.readPerm p (c.readPool false p hit)
  · intro p hit
    change (Region.mk (s.readReg64 .x2) 48).Contains p at hit
    rw [h.out] at hit
    rw [writable h.perm]
    exact c.writeOut p (subOut p hit)

def addCall {base : Word} {c : Call base} {s : Arm64.State}
    (h : Ready c true s) : Crypto.BlsFpAdd.ARM64.Standard.Call (scalarBase base true) := by
  let a := lane (left c.cpu) false
  let b := lane (right c.cpu) true
  let out := lane (dst c.cpu) true
  have subA : ∀ p, a.Contains p → (left c.cpu).Contains p := fun _ => lane_member rfl c.leftExtent
  have subB : ∀ p, b.Contains p → (right c.cpu).Contains p := fun _ => lane_member rfl c.rightExtent
  have subOut : ∀ p, out.Contains p → (dst c.cpu).Contains p := fun _ => lane_member rfl c.dstExtent
  refine {
    cpu := s, pc := h.atChild, live := h.live, standardCode := h.loaded, codeExtent := c.scalarExtent true,
    constantsExtent := c.poolExtent true, constantsMatch := h.poolMatches true, leftValid := ?_, rightValid := ?_,
    resultExtent := ?_, leftExtent := ?_, rightExtent := ?_, resultLeftDisjoint := ?_, resultRightDisjoint := ?_,
    codeDisjoint := ?_, constantsDisjoint := ?_, alignedResult := ?_, alignedLeft := ?_, alignedRight := ?_,
    alignedConstants := c.alignedPool true, alignedStack := h.stack, alignedReturn := h.returnPC,
    readLeft := ?_, readRight := ?_, readConstants := ?_, writeResult := ?_ }
  · change (readWords s.mem (s.readReg64 .x0)).value < modulus
    rw [h.a, h.valueA]
    exact c.canonicalLeft false
  · change (readWords s.mem (s.readReg64 .x1)).value < modulus
    rw [h.b, h.valueB]
    exact c.canonicalRight true
  · change (Region.mk (s.readReg64 .x2) 48).Valid
    rw [h.out]
    exact lane_valid rfl c.dstExtent true
  · change (Region.mk (s.readReg64 .x0) 48).Valid
    rw [h.a]
    exact lane_valid rfl c.leftExtent false
  · change (Region.mk (s.readReg64 .x1) 48).Valid
    rw [h.b]
    exact lane_valid rfl c.rightExtent true
  · change (Region.mk (s.readReg64 .x2) 48).Disjoint (Region.mk (s.readReg64 .x0) 48)
    rw [h.out, h.a]
    exact fun p hits => c.outputLeft p ⟨subOut p hits.1, subA p hits.2⟩
  · change (Region.mk (s.readReg64 .x2) 48).Disjoint (Region.mk (s.readReg64 .x1) 48)
    rw [h.out, h.b]
    exact fun p hits => c.outputRight p ⟨subOut p hits.1, subB p hits.2⟩
  · change (Region.mk (s.readReg64 .x2) 48).Disjoint (scalarRegion base true)
    rw [h.out]
    exact fun p hits => c.outputScalar true p ⟨subOut p hits.1, hits.2⟩
  · change (Region.mk (s.readReg64 .x2) 48).Disjoint (pool base true)
    rw [h.out]
    exact fun p hits => c.outputPool true p ⟨subOut p hits.1, hits.2⟩
  · change (s.readReg64 .x2).toNat % 8 = 0
    rw [h.out]
    exact lane_aligned c.alignedOut true
  · change (s.readReg64 .x0).toNat % 8 = 0
    rw [h.a]
    exact lane_aligned c.alignedLeft false
  · change (s.readReg64 .x1).toNat % 8 = 0
    rw [h.b]
    exact lane_aligned c.alignedRight true
  · intro p hit
    change (Region.mk (s.readReg64 .x0) 48).Contains p at hit
    rw [h.a] at hit
    exact h.readPerm p (c.readLeft p (subA p hit))
  · intro p hit
    change (Region.mk (s.readReg64 .x1) 48).Contains p at hit
    rw [h.b] at hit
    exact h.readPerm p (c.readRight p (subB p hit))
  · intro p hit
    exact h.readPerm p (c.readPool true p hit)
  · intro p hit
    change (Region.mk (s.readReg64 .x2) 48).Contains p at hit
    rw [h.out] at hit
    rw [writable h.perm]
    exact c.writeOut p (subOut p hit)

end Crypto.BlsFp2MulNrStandard.ARM64
