import Proofs.Ed25519PointAdd.X86Arguments
import Proofs.Ed25519PointEncode.X86Entry
import Proofs.Ed25519Add.X86Ambient
import Proofs.Ed25519Sub.X86Ambient
import Proofs.Ed25519FeMul.X86Ambient

namespace Crypto.Ed25519.PointAdd.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Keccak256 (byteLength)
open Crypto.Ed25519.PointEncode (PointBytes WellFormed)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Poly1305.X86_64 (CodeAuthority caller_enter_execution entered_caller_state callerStack callerEnter)
open Crypto.SHA512Block.X86_64 (MachineSeedAccess MachineSeedPath seedDecode)
open Crypto.Ed25519.PublicKey.X86_64 (checkedFragment fragmentPlacement_fromText callerEnter_granted)
open Crypto.ARM64.Imported (caller_region_contains_offset)

def wrapperRegion (base : Val) : Region := ⟨base, byteLength instructions⟩
def stackRegion (s : Cpu) : Region := ⟨s.regs.get .rsp - 712#64, 712⟩
def returnRegion (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def inputRegion (s : Cpu) : Region := ⟨s.regs.get .rdi, 128⟩
def rightRegion (s : Cpu) : Region := ⟨s.regs.get .rsi, 128⟩
def outputRegion (s : Cpu) : Region := ⟨s.regs.get .rdx, 128⟩
def coefficientRegion (base : Val) : Region := ⟨base + BitVec.ofNat 64 coefficientOffset, 32⟩

def childBytes : Operation → List (Array UInt8)
  | .multiply => Crypto.Ed25519.FeMul.X86_64.instructions
  | .add => Crypto.Ed25519.Add.X86_64.instructions
  | .sub => Crypto.Ed25519.Sub.X86_64.instructions

def childBase (base : Val) (op : Operation) := base + BitVec.ofNat 64 (fieldOffset op)

def childRegion (base : Val) (op : Operation) : Region := ⟨childBase base op, byteLength (childBytes op)⟩

def shared (base : Val) (s : Cpu) (p : Address) : Prop :=
  (wrapperRegion base).Contains p ∨ (∃ op, (childRegion base op).Contains p) ∨
    (returnRegion s).Contains p ∨ (inputRegion s).Contains p ∨
    (rightRegion s).Contains p ∨ (coefficientRegion base).Contains p

def borrow (base : Val) (s : Cpu) : BorrowScope where
  shared := shared base s
  exclusive p := (stackRegion s).Contains p ∨ (outputRegion s).Contains p

def pointAt (s : Cpu) (p : Val) : PointBytes :=
  Vector.ofFn fun i => UInt8.ofBitVec (s.mem.read (p + BitVec.ofNat 64 i.val))

structure Invocation (base : Val) where
  cpu : Cpu
  auth : Authority
  entry : cpu.rip = base
  live : cpu.ms = none
  code : loaded instructions base cpu
  wrapperCode : CodeAuthority instructions base auth
  child : ∀ op, loaded (childBytes op) (childBase base op) cpu
  childCode : ∀ op, CodeAuthority (childBytes op) (childBase base op) auth
  wrapperFits : (wrapperRegion base).Valid
  codeAligned : base.toNat % 8 = 0
  childFits : ∀ op, (childRegion base op).Valid
  inputFits : (inputRegion cpu).Valid
  rightFits : (rightRegion cpu).Valid
  coefficientFits : (coefficientRegion base).Valid
  outputFits : (outputRegion cpu).Valid
  returnFits : (returnRegion cpu).Valid
  stackFits : 712 ≤ (cpu.regs.get .rsp).toNat
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  inputAligned : (inputRegion cpu).base.toNat % 8 = 0
  rightAligned : (rightRegion cpu).base.toNat % 8 = 0
  outputAligned : (outputRegion cpu).base.toNat % 8 = 0
  returnPC : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  addresses : ∀ p, (borrow base cpu).protected p → canonical p = true
  stackShared : ∀ p, (stackRegion cpu).Contains p → ¬shared base cpu p
  outputShared : ∀ p, (outputRegion cpu).Contains p → ¬shared base cpu p
  stackOutput : (stackRegion cpu).Disjoint (outputRegion cpu)
  stackRead : ∀ p, (stackRegion cpu).Contains p → auth.readable p
  stackWrite : ∀ p, (stackRegion cpu).Contains p → auth.writable p
  returnRead : ∀ p, (returnRegion cpu).Contains p → auth.readable p
  inputRead : ∀ p, (inputRegion cpu).Contains p → auth.readable p
  rightRead : ∀ p, (rightRegion cpu).Contains p → auth.readable p
  coefficientRead : ∀ p, (coefficientRegion base).Contains p → auth.readable p
  outputWrite : ∀ p, (outputRegion cpu).Contains p → auth.writable p
  inputValid : WellFormed (pointAt cpu (inputRegion cpu).base)
  rightValid : WellFormed (pointAt cpu (rightRegion cpu).base)
  coefficientLoaded : ∀ i : Fin 32,
    UInt8.ofBitVec (cpu.mem.read ((coefficientRegion base).base + BitVec.ofNat 64 i.val)) =
      coefficientBytes[i.val]!

theorem Invocation.stackValid {base : Val} (c : Invocation base) : (stackRegion c.cpu).Valid := by
  have fits : 712#64 ≤ c.cpu.regs.get .rsp := c.stackFits
  change (c.cpu.regs.get .rsp - 712#64).toNat + 712 ≤ 2^64
  rw [BitVec.toNat_sub_of_le fits]
  have cap := (c.cpu.regs.get .rsp).isLt
  change 712 ≤ (c.cpu.regs.get .rsp).toNat at fits
  change (c.cpu.regs.get .rsp).toNat - 712 + 712 ≤ 2^64
  omega

def saveCode := callerEnter 584#64 7

def saved (s : Cpu) := run saveCode s

theorem saved_effect {base : Val} (c : Invocation base) :
    saved c.cpu = Crypto.Poly1305.X86_64.enteredCaller c.cpu 584#64 7 :=
  caller_enter_execution c.cpu 584#64 7 c.live

theorem saved_layout {base : Val} (c : Invocation base) :
    (saved c.cpu).rip = base + 17#64 ∧ (saved c.cpu).ms = none ∧
      (saved c.cpu).regs.get .rsp = c.cpu.regs.get .rsp - 632#64 ∧
      ∀ r : GPR, r ≠ .rsp → (saved c.cpu).regs.get r = c.cpu.regs.get r := by
  rw [saved_effect c]
  have effect := entered_caller_state c.cpu 584#64 7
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
    MachineSeedAccess seedDecode instructions base c.auth c.cpu saveCode := by
  have grants := callerEnter_granted (auth := c.auth) 584#64 7 c.live (fun i n p inside => by
    obtain ⟨j, fit, rfl⟩ := inside
    change j < 8 at fit
    have off : c.cpu.regs.get .rsp - BitVec.ofNat 64 (8 * (i + 1)) + BitVec.ofNat 64 j =
        (stackRegion c.cpu).base + BitVec.ofNat 64 (712 - 8 * (i + 1) + j) := by
      change c.cpu.regs.get .rsp - BitVec.ofNat 64 (8 * (i + 1)) + BitVec.ofNat 64 j =
        c.cpu.regs.get .rsp - 712#64 + BitVec.ofNat 64 (712 - 8 * (i + 1) + j)
      have distance : BitVec.ofNat 64 (712 - 8 * (i + 1)) =
          712#64 - BitVec.ofNat 64 (8 * (i + 1)) :=
        (BitVec.ofNat_sub_ofNat_of_le (w := 64) 712 (8 * (i + 1)) (by omega) (by omega)).symm
      rw [BitVec.ofNat_add, distance]
      bv_omega
    rw [off]
    have stack := caller_region_contains_offset _ c.stackValid (712 - 8 * (i + 1) + j)
      (by change 712 - 8 * (i + 1) + j < 712; omega)
    exact ⟨c.addresses _ (.inr (.inl stack)), c.stackWrite _ stack⟩)
  have check : checkedFragment seedDecode instructions 0 saveCode = true := by decide +kernel
  exact fragmentPlacement_fromText check
    (by simpa using c.entry) c.code c.wrapperCode grants (saved_layout c).2.1

theorem saved_path {base : Val} (c : Invocation base) :
    MachineSeedPath seedDecode instructions base c.auth c.cpu (saved c.cpu) :=
  MachineSeedPath.fragment (saved_placement c)

end Crypto.Ed25519.PointAdd.X86_64
