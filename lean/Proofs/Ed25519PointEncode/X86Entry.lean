import Proofs.Ed25519PointEncode.X86Code
import Proofs.Ed25519PointEncode.Reference
import Proofs.Ed25519PublicKey.X86SharedSHAFragment
import Proofs.Ed25519FePow.X86FreshContract
import Proofs.Ed25519Freeze.X86Ambient

namespace Crypto.Ed25519.PointEncode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Poly1305.X86_64 (CodeAuthority caller_enter_execution entered_caller_state callerStack)
open Crypto.SHA512Block.X86_64 (MachineSeedAccess MachineSeedPath seedDecode)
open Crypto.Ed25519.PublicKey.X86_64 (checkedFragment fragmentPlacement_fromText callerEnter_granted)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X25519.Add.X86_64 (memoryWords)

def encoderRegion (base : Val) : Region := ⟨base, byteLength encodeImage⟩
def stackRegion (s : Cpu) : Region := ⟨s.regs.get .rsp - 392#64, 392⟩
def returnRegion (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def inputRegion (s : Cpu) : Region := ⟨s.regs.get .rdi, 128⟩
def outputRegion (s : Cpu) : Region := ⟨s.regs.get .rsi, 32⟩
def exponentRegion (base : Val) : Region := ⟨base + BitVec.ofNat 64 exponentOffset, 32⟩
def powerBase (base : Val) : Val := base + BitVec.ofNat 64 powerOffset
def multiplyBase (base : Val) : Val := base + BitVec.ofNat 64 multiplyOffset
def freezeBase (base : Val) : Val := base + BitVec.ofNat 64 freezeOffset

def readFootprint (base : Val) (s : Cpu) (p : Address) : Prop :=
  (encoderRegion base).Contains p ∨ (Crypto.Ed25519.FePow.X86_64.wrapperArea (powerBase base)).Contains p ∨
    (Crypto.Ed25519.FePow.X86_64.multiplierArea (powerBase base)).Contains p ∨
    (⟨freezeBase base, byteLength Crypto.Ed25519.Freeze.x86Instructions⟩ : Region).Contains p ∨
    (exponentRegion base).Contains p ∨ (returnRegion s).Contains p ∨ (inputRegion s).Contains p

def borrow (base : Val) (s : Cpu) : BorrowScope where
  shared := readFootprint base s
  exclusive p := (stackRegion s).Contains p ∨ (outputRegion s).Contains p

def pointAt (s : Cpu) : PointBytes :=
  Vector.ofFn fun i => UInt8.ofBitVec (s.mem.read ((inputRegion s).base + BitVec.ofNat 64 i.val))

structure Invocation (base : Val) where
  cpu : Cpu
  auth : Authority
  entry : cpu.rip = base
  live : cpu.ms = none
  code : loaded encodeImage base cpu
  encodingCode : CodeAuthority encodeImage base auth
  power : loaded Crypto.Ed25519.FePow.X86_64.instructions (powerBase base) cpu
  powerCode : CodeAuthority Crypto.Ed25519.FePow.X86_64.instructions (powerBase base) auth
  multiplier : loaded Crypto.Ed25519.FePow.X86_64.childInstructions (multiplyBase base) cpu
  multiplierCode : CodeAuthority Crypto.Ed25519.FePow.X86_64.childInstructions (multiplyBase base) auth
  freeze : loaded Crypto.Ed25519.Freeze.x86Instructions (freezeBase base) cpu
  freezeCode : CodeAuthority Crypto.Ed25519.Freeze.x86Instructions (freezeBase base) auth
  encoderFits : (encoderRegion base).Valid
  powerFits : (Crypto.Ed25519.FePow.X86_64.wrapperArea (powerBase base)).Valid
  multiplierFits : (Crypto.Ed25519.FePow.X86_64.multiplierArea (powerBase base)).Valid
  freezeFits : (⟨freezeBase base, byteLength Crypto.Ed25519.Freeze.x86Instructions⟩ : Region).Valid
  exponentFits : (exponentRegion base).Valid
  inputFits : (inputRegion cpu).Valid
  outputFits : (outputRegion cpu).Valid
  returnFits : (returnRegion cpu).Valid
  stackFits : 392 ≤ (cpu.regs.get .rsp).toNat
  returnPC : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  addresses : ∀ p, (borrow base cpu).protected p → canonical p = true
  stackShared : ∀ p, (stackRegion cpu).Contains p → ¬readFootprint base cpu p
  outputShared : ∀ p, (outputRegion cpu).Contains p → ¬readFootprint base cpu p
  stackOutput : (stackRegion cpu).Disjoint (outputRegion cpu)
  stackRead : ∀ p, (stackRegion cpu).Contains p → auth.readable p
  stackWrite : ∀ p, (stackRegion cpu).Contains p → auth.writable p
  returnRead : ∀ p, (returnRegion cpu).Contains p → auth.readable p
  inputRead : ∀ p, (inputRegion cpu).Contains p → auth.readable p
  exponentRead : ∀ p, (exponentRegion base).Contains p → auth.readable p
  outputWrite : ∀ p, (outputRegion cpu).Contains p → auth.writable p
  permissions : ScopedAuthority (borrow base cpu) auth
  inputValid : WellFormed (pointAt cpu)
  literal : (memoryWords cpu (exponentRegion base).base).bytes = inverseExponent

theorem Invocation.stackValid {base : Val} (c : Invocation base) : (stackRegion c.cpu).Valid := by
  have fits : 392#64 ≤ c.cpu.regs.get .rsp := c.stackFits
  change (c.cpu.regs.get .rsp - 392#64).toNat + 392 ≤ 2^64
  rw [BitVec.toNat_sub_of_le fits]
  have cap := (c.cpu.regs.get .rsp).isLt
  change 392 ≤ (c.cpu.regs.get .rsp).toNat at fits
  change (c.cpu.regs.get .rsp).toNat - 392 + 392 ≤ 2^64
  omega

def saved (s : Cpu) := run encodeSave s

theorem saved_effect {base : Val} (c : Invocation base) :
    saved c.cpu = Crypto.Poly1305.X86_64.enteredCaller c.cpu 104#64 4 :=
  caller_enter_execution c.cpu 104#64 4 c.live

theorem saved_layout {base : Val} (c : Invocation base) :
    (saved c.cpu).rip = base + 14#64 ∧ (saved c.cpu).ms = none ∧
      (saved c.cpu).regs.get .rsp = c.cpu.regs.get .rsp - 152#64 ∧
      ∀ r : GPR, r ≠ .rsp → (saved c.cpu).regs.get r = c.cpu.regs.get r := by
  rw [saved_effect c]
  have effect := entered_caller_state c.cpu 104#64 4
  refine ⟨?_, effect.1.trans c.live, ?_, ?_⟩
  · rw [effect.2.1, c.entry]
    rfl
  · rw [effect.2.2.1, Regs.get_set_same]
    unfold callerStack
    bv_omega
  · intro r off
    rw [effect.2.2.1, Regs.get_set_ne _ _ _ _ (Ne.symm off)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
theorem saved_placement {base : Val} (c : Invocation base) :
    MachineSeedAccess seedDecode encodeImage base c.auth c.cpu encodeSave := by
  have grants := callerEnter_granted (auth := c.auth) 104#64 4 c.live (fun i n p inside => by
    obtain ⟨j, fit, rfl⟩ := inside
    change j < 8 at fit
    have off : c.cpu.regs.get .rsp - BitVec.ofNat 64 (8 * (i + 1)) + BitVec.ofNat 64 j =
        (stackRegion c.cpu).base + BitVec.ofNat 64 (392 - 8 * (i + 1) + j) := by
      change c.cpu.regs.get .rsp - BitVec.ofNat 64 (8 * (i + 1)) + BitVec.ofNat 64 j =
        c.cpu.regs.get .rsp - 392#64 + BitVec.ofNat 64 (392 - 8 * (i + 1) + j)
      have distance : BitVec.ofNat 64 (392 - 8 * (i + 1)) =
          392#64 - BitVec.ofNat 64 (8 * (i + 1)) :=
        (BitVec.ofNat_sub_ofNat_of_le (w := 64) 392 (8 * (i + 1)) (by omega) (by omega)).symm
      rw [BitVec.ofNat_add, distance]
      bv_omega
    rw [off]
    have stack := caller_region_contains_offset _ c.stackValid (392 - 8 * (i + 1) + j)
      (by change 392 - 8 * (i + 1) + j < 392; omega)
    exact ⟨c.addresses _ (.inr (.inl stack)), c.stackWrite _ stack⟩)
  have check : checkedFragment seedDecode encodeImage 0 encodeSave = true := by decide +kernel
  exact fragmentPlacement_fromText check
    (by simpa using c.entry) c.code c.encodingCode grants (saved_layout c).2.1

theorem saved_path {base : Val} (c : Invocation base) :
    MachineSeedPath seedDecode encodeImage base c.auth c.cpu (saved c.cpu) :=
  MachineSeedPath.fragment (saved_placement c)

end Crypto.Ed25519.PointEncode.X86_64
