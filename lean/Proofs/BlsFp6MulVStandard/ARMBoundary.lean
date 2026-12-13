import Proofs.BlsFp6MulVStandard.ARMPrepare
import Proofs.BlsFp6MulV.ARMRotation
import Proofs.BlsFp2MulNrStandard.ARMResources

namespace Crypto.BlsFp6MulVStandard.ARM64

open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.BlsFp6Neg (fullRegion fp2Region readFp2 readFp6 fp2_bytes_agree)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (Word slice slice_valid slice_inside slices_disjoint words_agree)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside writeWords_canRead writeWords_canWrite)

def stack (s : Arm64.State) : Region := ⟨s.sp - 240#64, 240⟩
def frame (s : Arm64.State) : Region := slice (stack s) 144 96
def localResult (s : Arm64.State) : Region := slice (stack s) 48 96
def innerStack (s : Arm64.State) : Region := slice (stack s) 0 48

open Image

def fp2Base (s : Arm64.State) := s.pc + BitVec.ofInt 64 arm64CalleeDelta
def pool (s : Arm64.State) (high : Bool) : Region := Crypto.BlsFp2MulNrStandard.ARM64.pool (fp2Base s) high

abbrev Readable (m : Arm64.Memory) (r : Region) :=
  ∀ off, off + 8 ≤ r.bytes → m.canRead (r.base + BitVec.ofNat 64 off) 8 = true
abbrev Writable (m : Arm64.Memory) (r : Region) :=
  ∀ off, off + 8 ≤ r.bytes → m.canWrite (r.base + BitVec.ofNat 64 off) 8 = true

structure Boundary (s : Arm64.State) : Prop where
  status : s.status = .Running
  stackAligned : s.spAligned = true
  stackValid : (stack s).Valid
  inputValid : (fullRegion (input s)).Valid
  outputValid : (fullRegion (output s)).Valid
  poolValid : ∀ hi, (pool s hi).Valid
  outputInput : (fullRegion (output s)).Disjoint (fullRegion (input s))
  stackInput : (stack s).Disjoint (fullRegion (input s))
  stackOutput : (stack s).Disjoint (fullRegion (output s))
  stackPool : ∀ hi, (stack s).Disjoint (pool s hi)
  readStack : Readable s.mem (stack s)
  writeStack : Writable s.mem (stack s)
  readInput : Readable s.mem (fullRegion (input s))
  writeOutput : Writable s.mem (fullRegion (output s))
  poolWords : ∀ hi, readWords s.mem (pool s hi).base = modulusWords
  canonical : (readFp6 s.mem (input s)).canonical

theorem frame_base (s : Arm64.State) : (frame s).base = s.sp - 96#64 := by
  simp only [frame, slice, stack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [show -240#64 + 144#64 = -96#64 by decide]

theorem local_base (s : Arm64.State) : (localResult s).base = temporary s := by
  simp only [localResult, slice, stack, temporary, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [show -240#64 + 48#64 = -192#64 by decide]

theorem local_region (s : Arm64.State) : localResult s = fp2Region (temporary s) := by
  change Region.mk (localResult s).base 96 = _
  rw [local_base]; rfl

theorem inner_region (s : Arm64.State) (p : Prepared s (arguments s)) :
    Crypto.BlsFp2MulNrStandard.ARM64.frame (childEntry s) = innerStack s := by
  unfold Crypto.BlsFp2MulNrStandard.ARM64.frame innerStack slice
  rw [(placed_child s p).2.2.2.1]
  simp [temporary, stack, BitVec.sub_sub]

theorem frame_valid (s : Arm64.State) (b : Boundary s) : (frame s).Valid :=
  slice_valid _ 144 96 b.stackValid (by change 144 + 96 ≤ 240; decide) (by decide)

theorem frame_inside (s : Arm64.State) (b : Boundary s) (addr : Word) :
    (frame s).Contains addr → (stack s).Contains addr :=
  slice_inside _ 144 96 b.stackValid (by change 144 + 96 ≤ 240; decide) (by decide) addr

theorem local_inside (s : Arm64.State) (b : Boundary s) (addr : Word) :
    (fp2Region (temporary s)).Contains addr → (stack s).Contains addr :=
  local_region s ▸ slice_inside _ 48 96 b.stackValid (by change 48 + 96 ≤ 240; decide) (by decide) addr

theorem inner_inside (s : Arm64.State) (b : Boundary s) (addr : Word) :
    (innerStack s).Contains addr → (stack s).Contains addr :=
  slice_inside _ 0 48 b.stackValid (by change 0 + 48 ≤ 240; decide) (by decide) addr

theorem frame_outside (s : Arm64.State) (b : Boundary s) (addr : Word)
    (held : ¬(frame s).Contains addr) : (frameMem s 96#64).cells addr = s.mem.cells addr := by
  have beyond := caller_outside_delta _ (frame_valid s b) addr held
  rw [frame_base] at beyond
  exact writeWords_outside _ _ _ 12 addr beyond

theorem window_r {m : Arm64.Memory} {r : Region} (allows : Readable m r)
    (off index : Nat) (fits : off + index + 8 ≤ r.bytes) :
    m.canRead (r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 index) 8 = true := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact allows _ fits

theorem window_w {m : Arm64.Memory} {r : Region} (allows : Writable m r)
    (off index : Nat) (fits : off + index + 8 ≤ r.bytes) :
    m.canWrite (r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 index) 8 = true := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact allows _ fits

theorem alignment_add (sp off : Word) (aligned : sp &&& 15#64 = 0#64)
    (offset : off &&& 15#64 = 0#64) : (sp + off) &&& 15#64 = 0#64 := by
  have low (p : Word) : (p &&& 15#64).toNat = p.toNat % 16 := by
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod p.toNat 4
  have spLow := congrArg BitVec.toNat aligned
  have offLow := congrArg BitVec.toNat offset
  rw [low] at spLow offLow
  apply BitVec.eq_of_toNat_eq
  rw [low, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2 ^ 64), Nat.add_mod, spLow, offLow]
  rfl

theorem prepared_boundary (s : Arm64.State) (b : Boundary s) : Prepared s (arguments s) := by
  have aligned : s.sp &&& 15#64 = 0#64 := beq_iff_eq.mp b.stackAligned
  have frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64 := by
    simpa only [BitVec.sub_eq_add_neg] using alignment_add s.sp (-96#64) aligned (by decide)
  apply prepared s b.stackAligned frameAligned
  intro i
  rw [← frame_base]
  exact window_w b.writeStack 144 (8 * i.val) (by have hi : i.val < 12 := i.isLt; change 144 + 8 * (i : Fin 12).val + 8 ≤ 240; omega)

end Crypto.BlsFp6MulVStandard.ARM64
