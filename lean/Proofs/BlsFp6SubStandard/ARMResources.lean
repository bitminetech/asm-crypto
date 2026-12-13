import Proofs.BlsFp6SubStandard.ARMLinked
import Proofs.BlsFp6SubStandard.EthLibAdapter

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace Crypto.BlsFp6SubStandard.ARM64

open Arm64
open Crypto.Baseline Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)

local notation "Child" => Crypto.BlsFp2SubStandard.ARM64.Call

def wrapperRegion (base : Word) : Region := ⟨base, 80⟩
def childRegion (base : Word) := Crypto.BlsFp2SubStandard.ARM64.wrapperRegion (childBase base)
def scalarRegion (base : Word) := Crypto.BlsFp2SubStandard.ARM64.scalarRegion (childBase base)
def pool (base : Word) := Crypto.BlsFp2SubStandard.ARM64.pool (childBase base)

def frame (s : State) : Region := ⟨s.sp - 96#64, 96⟩
def left (s : State) : Region := ⟨s.readReg64 .x0, 288⟩
def right (s : State) : Region := ⟨s.readReg64 .x1, 288⟩
def dst (s : State) : Region := ⟨s.readReg64 .x2, 288⟩

def laneOffset (i : Fin 3) : Nat := 96 * i.val
def lane (r : Region) (i : Fin 3) : Region := regionSlice r (laneOffset i) 96

private theorem lane_fits (i : Fin 3) : laneOffset i + 96 ≤ 288 := by
  have := i.isLt
  unfold laneOffset
  omega

theorem lane_valid {r : Region} (size : r.bytes = 288) (valid : r.Valid) (i : Fin 3) :
    (lane r i).Valid :=
  regionSlice_valid r _ _ valid (size.symm ▸ lane_fits i)

theorem lane_member {r : Region} (size : r.bytes = 288) (valid : r.Valid)
    {i : Fin 3} {p : Word} (inside : (lane r i).Contains p) : r.Contains p :=
  regionSlice_inside r _ _ valid (size.symm ▸ lane_fits i) p inside

theorem lane_aligned {r : Region} (aligned : r.base.toNat % 8 = 0) (i : Fin 3) :
    (lane r i).base.toNat % 8 = 0 := by
  simp [lane, laneOffset, regionSlice, BitVec.toNat_add, Nat.add_mod, Nat.mul_mod, Nat.mod_mod_of_dvd, aligned]

def upperFrame (s : State) := regionSlice (frame s) 48 48
def lowerFrame (s : State) := regionSlice (frame s) 0 48

def scope (base : Word) (s : State) : BorrowScope where
  shared p := (wrapperRegion base).Contains p ∨ (childRegion base).Contains p ∨
    (scalarRegion base).Contains p ∨ (pool base).Contains p ∨
    (left s).Contains p ∨ (right s).Contains p
  exclusive p := (frame s).Contains p ∨ (dst s).Contains p

structure Call (base : Word) where
  cpu : State
  pc : cpu.pc = base
  live : cpu.status = .Running
  wrapperLoaded : (wrapper base).CodeLoaded cpu.mem
  childLoaded : (child base).CodeLoaded cpu.mem
  scalarLoaded : (Crypto.BlsFp2SubStandard.ARM64.scalar (childBase base)).CodeLoaded cpu.mem
  alignedCode : base.toNat % 4 = 0
  alignedReturn : (cpu.readReg64 .lr).toNat % 4 = 0
  alignedSP : cpu.spAligned = true
  alignedLeft : (left cpu).base.toNat % 8 = 0
  alignedRight : (right cpu).base.toNat % 8 = 0
  alignedOut : (dst cpu).base.toNat % 8 = 0
  alignedPool : (pool base).base.toNat % 8 = 0
  wrapperExtent : (wrapperRegion base).Valid
  childExtent : (childRegion base).Valid
  scalarExtent : (scalarRegion base).Valid
  leftExtent : (left cpu).Valid
  rightExtent : (right cpu).Valid
  dstExtent : (dst cpu).Valid
  poolExtent : (pool base).Valid
  stackExtent : (frame cpu).Valid
  stackNoWrap : 96 ≤ cpu.sp.toNat
  outputLeft : (dst cpu).Disjoint (left cpu)
  outputRight : (dst cpu).Disjoint (right cpu)
  outputWrapper : (dst cpu).Disjoint (wrapperRegion base)
  outputChild : (dst cpu).Disjoint (childRegion base)
  outputScalar : (dst cpu).Disjoint (scalarRegion base)
  outputPool : (dst cpu).Disjoint (pool base)
  stackLeft : (frame cpu).Disjoint (left cpu)
  stackRight : (frame cpu).Disjoint (right cpu)
  stackDst : (frame cpu).Disjoint (dst cpu)
  stackWrapper : (frame cpu).Disjoint (wrapperRegion base)
  stackChild : (frame cpu).Disjoint (childRegion base)
  stackScalar : (frame cpu).Disjoint (scalarRegion base)
  stackPool : (frame cpu).Disjoint (pool base)
  readLeft : ∀ p, (left cpu).Contains p → cpu.mem.canRead p 1 = true
  readRight : ∀ p, (right cpu).Contains p → cpu.mem.canRead p 1 = true
  readPool : ∀ p, (pool base).Contains p → cpu.mem.canRead p 1 = true
  readFrame : ∀ p, (frame cpu).Contains p → cpu.mem.canRead p 1 = true
  writeOut : ∀ p, (dst cpu).Contains p → cpu.mem.canWrite p 1 = true
  writeFrame : ∀ p, (frame cpu).Contains p → cpu.mem.canWrite p 1 = true
  modulusMatches : readWords cpu.mem (pool base).base = modulusWords
  canonicalLeft : ∀ i hi,
    (readWords cpu.mem (Crypto.BlsFp2SubStandard.ARM64.lane (lane (left cpu) i) hi).base).value < modulus
  canonicalRight : ∀ i hi,
    (readWords cpu.mem (Crypto.BlsFp2SubStandard.ARM64.lane (lane (right cpu) i) hi).base).value < modulus

structure SharedInputs {base : Word} (c : Call base) (s : State) : Prop where
  cells : SameCellsOn (scope base c.cpu).shared c.cpu.mem s.mem
  perms : ∀ p, s.mem.perm p = c.cpu.mem.perm p

structure Ready {base : Word} (c : Call base) (i : Fin 3) (s : State) : Prop where
  pc : s.pc = childBase base
  loaded : (child base).CodeLoaded s.mem
  loadedScalar : (Crypto.BlsFp2SubStandard.ARM64.scalar (childBase base)).CodeLoaded s.mem
  live : s.status = .Running
  left : s.readReg64 .x0 = (lane (left c.cpu) i).base
  right : s.readReg64 .x1 = (lane (right c.cpu) i).base
  dst : s.readReg64 .x2 = (lane (dst c.cpu) i).base
  alignedSP : s.spAligned = true
  alignedReturn : (s.readReg64 .lr).toNat % 4 = 0
  sp : s.sp = c.cpu.sp - 48#64
  inputs : SharedInputs c s

theorem lower_member {s : State} (valid : (frame s).Valid) {p : Word}
    (inside : (lowerFrame s).Contains p) : (frame s).Contains p :=
  regionSlice_inside (frame s) 0 48 valid (by change 48 ≤ 96; decide) p inside

theorem upper_member {s : State} (valid : (frame s).Valid) {p : Word}
    (inside : (upperFrame s).Contains p) : (frame s).Contains p :=
  regionSlice_inside (frame s) 48 48 valid (by change 96 ≤ 96; decide) p inside

theorem child_aligned {base : Word} (aligned : base.toNat % 4 = 0) : (childBase base).toNat % 4 = 0 := by
  change (base + (BitVec.ofInt 64 Image.arm64ChildDelta)).toNat % 4 = 0
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64), Nat.add_mod, aligned]
  rw [show (BitVec.ofInt 64 Image.arm64ChildDelta).toNat % 4 = 0 by decide +kernel]

end Crypto.BlsFp6SubStandard.ARM64
