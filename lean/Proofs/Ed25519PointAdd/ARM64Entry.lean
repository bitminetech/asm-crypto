import Proofs.Ed25519PointAdd.ARM64Call
import Proofs.Ed25519FeMul.ARM64Ambient
import Proofs.Ed25519Add.ARM64Ambient
import Proofs.Ed25519Sub.ARM64Ambient

namespace Crypto.Ed25519.PointAdd.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (enter_caller reserveLocals)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem)
open Crypto.Ed25519.PointEncode (PointBytes WellFormed)

abbrev Word := BitVec 64

def wrapperRegion (base : Word) : Region := ⟨base, 552⟩
def inputRegion (s : State) : Region := ⟨s.readReg64 .x0, 128⟩
def rightRegion (s : State) : Region := ⟨s.readReg64 .x1, 128⟩
def outputRegion (s : State) : Region := ⟨s.readReg64 .x2, 128⟩
def coefficientRegion (base : Word) : Region := ⟨base + BitVec.ofNat 64 coefficientOffset, 32⟩
def stackRegion (s : State) : Region := ⟨s.sp - 736#64, 736⟩

def childBase (base : Word) (op : Operation) : Word :=
  base + BitVec.ofNat 64 (fieldOffset op)

def childRegion (base : Word) : Operation → Region
  | .multiply => Crypto.Ed25519.FeMul.ARM64.imageRegion (childBase base .multiply)
  | .add => Crypto.Ed25519.Add.ARM64.Standard.imageRegion (childBase base .add)
  | .sub => Crypto.Ed25519.Sub.ARM64.Standard.imageRegion (childBase base .sub)

def childImage (base : Word) : Operation → Program
  | .multiply => Crypto.Ed25519.FeMul.ARM64.image (childBase base .multiply)
  | .add => Crypto.Ed25519.Add.ARM64.image (childBase base .add)
  | .sub => Crypto.Ed25519.Sub.ARM64.image (childBase base .sub)

def shared (base : Word) (s : State) (p : Word) : Prop :=
  (wrapperRegion base).Contains p ∨ (∃ op, (childRegion base op).Contains p) ∨ ((inputRegion s).Contains p ∨ (rightRegion s).Contains p ∨ (coefficientRegion base).Contains p)

def borrow (base : Word) (s : State) : BorrowScope where
  shared := shared base s
  exclusive p := (stackRegion s).Contains p ∨ (outputRegion s).Contains p

def pointAt (s : State) (p : Word) : PointBytes :=
  Vector.ofFn fun j => UInt8.ofBitVec (s.mem.read8 (p + BitVec.ofNat 64 j.val))

structure Invocation (base : Word) where
  cpu : State
  entry : cpu.pc = base
  live : cpu.status = .Running
  text : (program base).CodeLoaded cpu.mem
  child : ∀ op, (childImage base op).CodeLoaded cpu.mem
  wrapperFits : (wrapperRegion base).Valid
  codeAligned : base.toNat % 8 = 0
  childFits : ∀ op, (childRegion base op).Valid
  inputFits : (inputRegion cpu).Valid
  rightFits : (rightRegion cpu).Valid
  coefficientFits : (coefficientRegion base).Valid
  outputFits : (outputRegion cpu).Valid
  stackFits : 736 ≤ cpu.sp.toNat
  inputAligned : (inputRegion cpu).base.toNat % 8 = 0
  rightAligned : (rightRegion cpu).base.toNat % 8 = 0
  outputAligned : (outputRegion cpu).base.toNat % 8 = 0
  stackAligned : cpu.spAligned = true
  returnAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  inputValid : WellFormed (pointAt cpu (inputRegion cpu).base)
  rightValid : WellFormed (pointAt cpu (rightRegion cpu).base)
  coefficientLoaded : ∀ i : Fin 32,
    UInt8.ofBitVec (cpu.mem.read8 ((coefficientRegion base).base + BitVec.ofNat 64 i.val)) =
      coefficientBytes[i.val]!
  coefficientRead : ∀ p, (coefficientRegion base).Contains p → cpu.mem.canRead p 1 = true
  rightRead : ∀ p, (rightRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  inputRead : ∀ p, (inputRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  stackRead : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  stackWrite : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  outputWrite : ∀ p, (outputRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  stackShared : ∀ p, (stackRegion cpu).Contains p → ¬shared base cpu p
  outputShared : ∀ p, (outputRegion cpu).Contains p → ¬shared base cpu p
  stackOutput : (stackRegion cpu).Disjoint (outputRegion cpu)

theorem Invocation.stackValid {base : Word} (c : Invocation base) : (stackRegion c.cpu).Valid := by
  have fits : 736#64 ≤ c.cpu.sp := c.stackFits
  change (c.cpu.sp - 736#64).toNat + 736 ≤ 2 ^ 64
  rw [BitVec.toNat_sub_of_le fits]
  have limit := c.cpu.sp.isLt
  change 736 ≤ c.cpu.sp.toNat at fits
  change c.cpu.sp.toNat - 736 + 736 ≤ 2 ^ 64
  omega

theorem Invocation.savedSlotWrite {base : Word} (c : Invocation base) (i : Fin 12) :
    c.cpu.mem.canWrite (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  have atSlot : c.cpu.sp - 96#64 = (stackRegion c.cpu).base + 640#64 := by
    change c.cpu.sp - 96#64 = c.cpu.sp - 736#64 + 640#64
    bv_omega
  rw [atSlot, BitVec.add_assoc, ← show BitVec.ofNat 64 640 = 640#64 from rfl, ← BitVec.ofNat_add]
  exact caller_region_write _ _ c.stackValid c.stackWrite _ _ (by change 640 + 8 * i.val + 8 ≤ 736; have := i.isLt; omega)

def saved (s : State) := runDecoded (Crypto.Poly1305.ARM64.callerEnter 576) s

theorem addAligned16 (sp delta : Word) (aligned : sp &&& 15#64 = 0#64)
    (deltaAligned : delta.toNat % 16 = 0) : (sp + delta) &&& 15#64 = 0#64 := by
  have h := congrArg BitVec.toNat aligned
  rw [BitVec.toNat_and] at h
  change sp.toNat &&& (2^4 - 1) = 0 at h
  rw [Nat.and_two_pow_sub_one_eq_mod] at h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_add]
  change ((sp.toNat + delta.toNat) % 2^64) &&& (2^4 - 1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by decide : 2^4 ∣ 2^64)]
  omega

private theorem frameAligned (sp : Word) (align : sp &&& 15#64 = 0#64) :
    (sp - 96#64) &&& 15#64 = 0#64 := by
  rw [BitVec.sub_eq_add_neg]
  exact addAligned16 sp _ align (by decide)

theorem Invocation.saved_effect {base : Word} (c : Invocation base) :
    saved c.cpu = reserveLocals (enteredState c.cpu 96#64) 576#12 :=
  enter_caller c.cpu 576#12 c.stackAligned
    (frameAligned c.cpu.sp (beq_iff_eq.mp c.stackAligned)) c.savedSlotWrite

end Crypto.Ed25519.PointAdd.ARM64
