import Proofs.Ed25519PointEncode.ARM64Finish
import Proofs.Ed25519FePow.ARM64FreshAmbient
import Proofs.Ed25519Freeze.ARM64Ambient

namespace Crypto.Ed25519.PointEncode.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (enter_caller reserveLocals)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem)
open EthLib.Base.ByteOrder (toLE)

abbrev Word := BitVec 64

def encoderRegion (base : Word) : Region := ⟨base, 168⟩
def inputRegion (s : State) : Region := ⟨s.readReg64 .x0, 128⟩
def outputRegion (s : State) : Region := ⟨s.readReg64 .x1, 32⟩
def stackRegion (s : State) : Region := ⟨s.sp - 448#64, 448⟩
def exponentRegion (base : Word) : Region := ⟨base + BitVec.ofNat 64 exponentOffset, 32⟩

def powerRegion (base : Word) :=
  Crypto.Ed25519.FePow.ARM64.wrapperArea (base + BitVec.ofNat 64 powerOffset)

def multiplyRegion (base : Word) :=
  Crypto.Ed25519.FeMul.ARM64.imageRegion (base + BitVec.ofNat 64 multiplyOffset)

def freezeRegion (base : Word) :=
  Crypto.Ed25519.Freeze.ARM64.imageRegion (base + BitVec.ofNat 64 freezeOffset)

def readFootprint (base : Word) (s : State) (p : Word) : Prop :=
  (encoderRegion base).Contains p ∨ (powerRegion base).Contains p ∨
  (multiplyRegion base).Contains p ∨ (freezeRegion base).Contains p ∨
  (exponentRegion base).Contains p ∨ (inputRegion s).Contains p

def borrow (base : Word) (s : State) : BorrowScope where
  shared := readFootprint base s
  exclusive p := (stackRegion s).Contains p ∨ (outputRegion s).Contains p

def pointAt (s : State) : PointBytes :=
  Vector.ofFn fun j => UInt8.ofBitVec (s.mem.read8 ((inputRegion s).base + BitVec.ofNat 64 j.val))

structure Invocation (base : Word) where
  cpu : State
  entry : cpu.pc = base
  live : cpu.status = .Running
  encoder : (image base).CodeLoaded cpu.mem
  power : (Crypto.Ed25519.FePow.ARM64.powerProgram (powerRegion base).base).CodeLoaded cpu.mem
  multiplier : (Crypto.Ed25519.FeMul.ARM64.image (multiplyRegion base).base).CodeLoaded cpu.mem
  freeze : (Crypto.Ed25519.Freeze.ARM64.image (freezeRegion base).base).CodeLoaded cpu.mem
  encoderFits : (encoderRegion base).Valid
  codeAligned : base.toNat % 8 = 0
  powerFits : (powerRegion base).Valid
  multiplierFits : (multiplyRegion base).Valid
  freezeFits : (freezeRegion base).Valid
  exponentFits : (exponentRegion base).Valid
  inputFits : (inputRegion cpu).Valid
  outputFits : (outputRegion cpu).Valid
  stackFits : 448 ≤ cpu.sp.toNat
  inputAligned : (inputRegion cpu).base.toNat % 8 = 0
  outputAligned : (outputRegion cpu).base.toNat % 8 = 0
  stackAligned : cpu.spAligned = true
  returnAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  inputValid : WellFormed (pointAt cpu)
  literal : (Crypto.Ed25519.FePow.ARM64.fieldAt cpu (exponentRegion base).base) = toLE 32 (prime - 2)
  inputRead : ∀ p, (inputRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  literalRead : ∀ p, (exponentRegion base).Contains p → cpu.mem.canRead p 1 = true
  stackRead : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  stackWrite : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  outputWrite : ∀ p, (outputRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  stackShared : ∀ p, (stackRegion cpu).Contains p → ¬ readFootprint base cpu p
  outputShared : ∀ p, (outputRegion cpu).Contains p → ¬ readFootprint base cpu p
  stackOutput : (stackRegion cpu).Disjoint (outputRegion cpu)

theorem Invocation.stackValid {base : Word} (c : Invocation base) : (stackRegion c.cpu).Valid := by
  have fits : 448#64 ≤ c.cpu.sp := c.stackFits
  change (c.cpu.sp - 448#64).toNat + 448 ≤ 2 ^ 64
  rw [BitVec.toNat_sub_of_le fits]
  have limit := c.cpu.sp.isLt
  change 448 ≤ c.cpu.sp.toNat at fits
  change c.cpu.sp.toNat - 448 + 448 ≤ 2 ^ 64
  omega

theorem Invocation.savedSlotWrite {base : Word} (c : Invocation base) (i : Fin 12) :
    c.cpu.mem.canWrite (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  have atSlot : c.cpu.sp - 96#64 = (stackRegion c.cpu).base + 352#64 := by
    change c.cpu.sp - 96#64 = c.cpu.sp - 448#64 + 352#64
    bv_omega
  rw [atSlot, BitVec.add_assoc, ← show BitVec.ofNat 64 352 = 352#64 from rfl, ← BitVec.ofNat_add]
  exact caller_region_write _ _ c.stackValid c.stackWrite _ _ (by change 352 + 8 * i.val + 8 ≤ 448; have := i.isLt; omega)

def saved (s : State) := runDecoded prologue s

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
    saved c.cpu = reserveLocals (enteredState c.cpu 96#64) 96#12 :=
  enter_caller c.cpu 96#12 c.stackAligned
    (frameAligned c.cpu.sp (beq_iff_eq.mp c.stackAligned)) c.savedSlotWrite

end Crypto.Ed25519.PointEncode.ARM64
