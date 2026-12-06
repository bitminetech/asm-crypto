import Proofs.Ed25519FePow.ARM64CallResult
import Proofs.ARM64.ImportedCallerEntry
import Proofs.ARM64.ImportedInterleavingModel
import Proofs.Ed25519FePow.ARM64LoopProbe

namespace Crypto.Ed25519.FePow.ARM64

open Arm64
open Crypto.Baseline
open Crypto.ARM64.Imported (BorrowEnvironment caller_outside_delta caller_region_contains_offset caller_region_read caller_region_write)
open Crypto.Ed25519.PublicKey.ARM64 (fieldAt fieldProgram subAligned)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open EthLib.Base.ByteOrder (ofLE)

def entryRegion (base : Word) : Region := ⟨base, instructions.length * 4⟩
def multiplierRegion (base : Word) : Region :=
  ⟨base + BitVec.ofNat 64 multiplierOffset, multiplierInstructions.length * 4⟩
def stackRegion (s : State) : Region := ⟨s.sp - 224#64, 224⟩
def inputRegion (s : State) : Region := ⟨s.readReg64 .x0, 32⟩
def exponentRegion (s : State) : Region := ⟨s.readReg64 .x1, 32⟩
def outputRegion (s : State) : Region := ⟨s.readReg64 .x2, 32⟩

def scope (base : Word) (s : State) : BorrowScope where
  shared p := (entryRegion base).Contains p ∨ (multiplierRegion base).Contains p ∨
    (inputRegion s).Contains p ∨ (exponentRegion s).Contains p
  exclusive p := (stackRegion s).Contains p ∨ (outputRegion s).Contains p

structure Invocation (base : Word) where
  cpu : State
  entry : cpu.pc = base
  live : cpu.status = .Running
  code : (powerProgram base).CodeLoaded cpu.mem
  multiplier : (fieldProgram .mul (base + BitVec.ofNat 64 multiplierOffset)).CodeLoaded cpu.mem
  codeExtent : (entryRegion base).Valid
  multiplierExtent : (multiplierRegion base).Valid
  inputExtent : (inputRegion cpu).Valid
  exponentExtent : (exponentRegion cpu).Valid
  outputExtent : (outputRegion cpu).Valid
  inputAligned : (inputRegion cpu).base.toNat % 8 = 0
  exponentAligned : (exponentRegion cpu).base.toNat % 8 = 0
  outputAligned : (outputRegion cpu).base.toNat % 8 = 0
  exponentFits : ofLE (fieldAt cpu (cpu.readReg64 .x1)) < 2 ^ 255
  stackAligned : cpu.spAligned = true
  stackFits : 224 ≤ cpu.sp.toNat
  linkAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  stackCode : (stackRegion cpu).Disjoint (entryRegion base)
  stackMultiplier : (stackRegion cpu).Disjoint (multiplierRegion base)
  stackInput : (stackRegion cpu).Disjoint (inputRegion cpu)
  stackExponent : (stackRegion cpu).Disjoint (exponentRegion cpu)
  stackOutput : (stackRegion cpu).Disjoint (outputRegion cpu)
  outputCode : (outputRegion cpu).Disjoint (entryRegion base)
  outputMultiplier : (outputRegion cpu).Disjoint (multiplierRegion base)
  inputRead : ∀ p, (inputRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  exponentRead : ∀ p, (exponentRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  outputWrite : ∀ p, (outputRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  stackRead : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  stackWrite : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  permissions : ScopedPermissions (scope base cpu) cpu.mem

def Invocation.Environment {base : Word} (call : Invocation base) :=
  BorrowEnvironment (scope base call.cpu) (fun _ => True)

structure SamePublic {base : Word} (a b : Invocation base) : Prop where
  stack : a.cpu.sp = b.cpu.sp
  inputPointer : a.cpu.readReg64 .x0 = b.cpu.readReg64 .x0
  exponentPointer : a.cpu.readReg64 .x1 = b.cpu.readReg64 .x1
  outputPointer : a.cpu.readReg64 .x2 = b.cpu.readReg64 .x2
  returnPointer : a.cpu.readReg64 .lr = b.cpu.readReg64 .lr
  exponent : fieldAt a.cpu (a.cpu.readReg64 .x1) = fieldAt b.cpu (b.cpu.readReg64 .x1)

theorem Invocation.stack_valid {base : Word} (call : Invocation base) : (stackRegion call.cpu).Valid := by
  have fits : 224#64 ≤ call.cpu.sp := call.stackFits
  change (call.cpu.sp - 224#64).toNat + 224 ≤ 2 ^ 64
  rw [BitVec.toNat_sub_of_le fits]
  change call.cpu.sp.toNat - 224 + 224 ≤ 2 ^ 64
  have limit := call.cpu.sp.isLt
  change 224 ≤ call.cpu.sp.toNat at fits
  omega

private theorem stack_offset (sp : Word) (d n : Nat) (gap : d + n = 224) :
    sp - 224#64 + BitVec.ofNat 64 n = sp - BitVec.ofNat 64 d := by
  have cut : (224#64 : Word) = BitVec.ofNat 64 d + BitVec.ofNat 64 n := by rw [← BitVec.ofNat_add, gap]
  rw [cut, ← BitVec.sub_sub, BitVec.sub_add_cancel]

theorem Invocation.setupAccess {base : Word} (call : Invocation base) : SetupAccess call.cpu := by
  let s := call.cpu
  have available : 224 ≤ s.sp.toNat := call.stackFits
  have aligned : s.sp &&& 15#64 = 0#64 := beq_iff_eq.mp call.stackAligned
  refine ⟨⟨call.stackAligned, subAligned s.sp 96 (by omega) (by decide) aligned, ?_⟩,
    Nat.le_trans (by decide) call.stackFits, ?_, ?_, ?_⟩
  · intro i
    have addr := stack_offset s.sp 96 128 (by decide)
    change s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
    rw [← addr, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_write _ _ call.stack_valid call.stackWrite _ _ (by
      change 128 + 8 * i.val + 8 ≤ 224
      have := i.isLt
      omega)
  · intro i
    exact caller_region_read _ _ call.inputExtent call.inputRead _ _ (by
      change 8 * i.val + 8 ≤ 32
      have := i.isLt
      omega)
  · intro i
    have addr := stack_offset s.sp 160 64 (by decide)
    change s.mem.canWrite (s.sp - 160#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
    rw [← addr, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_write _ _ call.stack_valid call.stackWrite _ _ (by
      change 64 + 8 * i.val + 8 ≤ 224
      have := i.isLt
      omega)
  · intro i
    let frame : Region := ⟨s.sp - 96#64, 96⟩
    have fits : (96#64 : Word) ≤ s.sp := by change 96 ≤ s.sp.toNat; omega
    have stack : (224#64 : Word) ≤ s.sp := call.stackFits
    have valid : frame.Valid := by
      change (s.sp - 96#64).toNat + 96 ≤ 2 ^ 64
      rw [BitVec.toNat_sub_of_le fits]
      change s.sp.toNat - 96 + 96 ≤ 2 ^ 64
      have lim := s.sp.isLt
      change 96 ≤ s.sp.toNat at fits
      omega
    apply caller_outside_delta frame valid
    intro included
    let p := s.readReg64 .x0 + BitVec.ofNat 64 i.val
    have inStack : (stackRegion s).Contains p := by
      change (s.sp - 224#64).toNat ≤ p.toNat ∧ p.toNat < (s.sp - 224#64).toNat + 224
      change (s.sp - 96#64).toNat ≤ p.toNat ∧ p.toNat < (s.sp - 96#64).toNat + 96 at included
      rw [BitVec.toNat_sub_of_le stack]
      rw [BitVec.toNat_sub_of_le fits] at included
      change s.sp.toNat - 224 ≤ p.toNat ∧ p.toNat < s.sp.toNat - 224 + 224
      change s.sp.toNat - 96 ≤ p.toNat ∧ p.toNat < s.sp.toNat - 96 + 96 at included
      omega
    exact call.stackInput p ⟨inStack, caller_region_contains_offset _ call.inputExtent _ i.isLt⟩

theorem Invocation.table {base : Word} (call : Invocation base) :
    ExponentTable (call.cpu.readReg64 .x1) (ofLE (fieldAt call.cpu (call.cpu.readReg64 .x1))) call.cpu := by
  refine ⟨?_, fun i => exponent_read call.cpu _ i⟩
  intro i
  exact caller_region_read _ _ call.exponentExtent call.exponentRead _ _ (by
    change 8 * i.val + 8 ≤ 32
    have := i.isLt
    omega)

end Crypto.Ed25519.FePow.ARM64
