import Proofs.Ed25519FePow.RISCV64Entry
import Proofs.Ed25519FePow.RISCV64Loop
import Proofs.ARM64.ImportedCallerEntry

namespace Crypto.Ed25519.FePow.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.Baseline (BorrowScope Region)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset caller_region_read)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText FieldOperation PointByteArea ExponentWordMemory
  fieldAt forwardEven powerSetAccumulator snapshotCode)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64
open EthLib.Base.ByteOrder (ofLE)

def entryRegion (base : Addr) : Region := ⟨base, 178⟩
def multiplierRegion (base : Addr) : Region := ⟨base + 368#64, 660⟩
def stackRegion (s : CPU) : Region := ⟨s.reg 2#5 - 240#64, 240⟩
def inputRegion (s : CPU) : Region := ⟨s.reg 10#5, 32⟩
def exponentRegion (s : CPU) : Region := ⟨s.reg 11#5, 32⟩
def outputRegion (s : CPU) : Region := ⟨s.reg 12#5, 32⟩

def scope (base : Addr) (s : CPU) : BorrowScope where
  shared p := (entryRegion base).Contains p ∨ (multiplierRegion base).Contains p ∨
    (inputRegion s).Contains p ∨ (exponentRegion s).Contains p
  exclusive p := (stackRegion s).Contains p ∨ (outputRegion s).Contains p

structure Invocation (base : Addr) where
  cpu : CPU
  entry : cpu.pc = base
  even : base.toNat % 2 = 0
  text : CallerText instructions base 178 cpu
  multiplier : CallerText FieldOperation.mul.image (base + 368#64) 660 cpu
  stack : PointByteArea cpu (stackRegion cpu).base 240
  stackFits : 240 ≤ (cpu.reg 2#5).toNat
  inputRAM : RAMWindow (inputRegion cpu).base 32
  exponentRAM : RAMWindow (exponentRegion cpu).base 32
  outputRAM : RAMWindow (outputRegion cpu).base 32
  inputAligned : (inputRegion cpu).base.toNat % 8 = 0
  exponentAligned : (exponentRegion cpu).base.toNat % 8 = 0
  outputAligned : (outputRegion cpu).base.toNat % 8 = 0
  exponentFits : ofLE (fieldAt cpu (cpu.reg 11#5)) < 2 ^ 255
  returnEven : (cpu.reg 1#5).toNat % 2 = 0
  stackInput : (stackRegion cpu).Disjoint (inputRegion cpu)
  stackExponent : (stackRegion cpu).Disjoint (exponentRegion cpu)
  stackOutput : (stackRegion cpu).Disjoint (outputRegion cpu)
  stackCode : (stackRegion cpu).Disjoint (entryRegion base)
  stackMultiplier : (stackRegion cpu).Disjoint (multiplierRegion base)
  outputCode : (outputRegion cpu).Disjoint (entryRegion base)
  outputMultiplier : (outputRegion cpu).Disjoint (multiplierRegion base)
  inputRead : ∀ p, (inputRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  exponentRead : ∀ p, (exponentRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  outputWrite : ∀ p, (outputRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  permissions : ScopedPermissions (scope base cpu) cpu.mem

structure SamePublic {base : Addr} (a b : Invocation base) : Prop where
  stack : a.cpu.reg 2#5 = b.cpu.reg 2#5
  source : a.cpu.reg 10#5 = b.cpu.reg 10#5
  table : a.cpu.reg 11#5 = b.cpu.reg 11#5
  destination : a.cpu.reg 12#5 = b.cpu.reg 12#5
  returnAddress : a.cpu.reg 1#5 = b.cpu.reg 1#5
  exponent : fieldAt a.cpu (a.cpu.reg 11#5) = fieldAt b.cpu (b.cpu.reg 11#5)

theorem stack_pointer (s : CPU) (off distance : Nat) (total : off + distance = 240) :
    (stackRegion s).base + BitVec.ofNat 64 off = s.reg 2#5 - BitVec.ofNat 64 distance := by
  change s.reg 2#5 - 240#64 + BitVec.ofNat 64 off = _
  have sum : (240#64 : Addr) = BitVec.ofNat 64 distance + BitVec.ofNat 64 off := by
    rw [← BitVec.ofNat_add, Nat.add_comm, total]
  rw [sum, ← BitVec.sub_sub, BitVec.sub_add_cancel]

theorem stack_slice_outside {base p : Addr} (call : Invocation base)
    (outside : ¬(stackRegion call.cpu).Contains p) (off count : Nat)
    (nonempty : 0 < count) (fits : off + count ≤ 240) :
    count ≤ (p - ((stackRegion call.cpu).base + BitVec.ofNat 64 off)).toNat := by
  let stack := stackRegion call.cpu
  let start := stack.base + BitVec.ofNat 64 off
  let slice : Region := ⟨start, count⟩
  have extent : stack.base.toNat + 240 ≤ 2 ^ 64 := call.stack.ram.noWrap
  have offFits : off < 2 ^ 64 := by omega
  have startFits : stack.base.toNat + off < 2 ^ 64 := by omega
  have address : start.toNat = stack.base.toNat + off := by
    simp only [start, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt offFits, Nat.mod_eq_of_lt startFits]
  have valid : slice.Valid := by
    change start.toNat + count ≤ 2 ^ 64
    rw [address]
    omega
  apply caller_outside_delta slice valid
  intro member
  apply outside
  change stack.base.toNat ≤ p.toNat ∧ p.toNat < stack.base.toNat + 240
  change start.toNat ≤ p.toNat ∧ p.toNat < start.toNat + count at member
  rw [address] at member
  omega

private theorem word_of_region (s : CPU) {region : Region} (wordCount : region.bytes = 32)
    (ram : RAMWindow region.base 32) (aligned : region.base.toNat % 8 = 0)
    (read : ∀ p, region.Contains p → s.mem.canRead p 1 = true) (i : Fin 4) :
    ExponentWordMemory s (region.base + BitVec.ofNat 64 (8 * i.val)) := by
  have fit : 8 * i.val + 8 ≤ 32 := by have := i.isLt; omega
  have size : region.Valid := by change _ + region.bytes ≤ _; rw [wordCount]; exact ram.noWrap
  have native : (region.base + BitVec.ofNat 64 (8 * i.val)).toNat = region.base.toNat + 8 * i.val := by
    have upper := ram.noWrap
    have addFits : region.base.toNat + 8 * i.val < 2 ^ 64 := by omega
    have small : 8 * i.val < 2 ^ 64 := by omega
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt addFits]
  refine ⟨ram.offset fit (by decide), ?_, caller_region_read _ _ size read _ _ (wordCount.symm ▸ fit)⟩
  rw [native, Nat.add_mod, aligned, Nat.mul_mod_right, Nat.zero_add, Nat.zero_mod]

theorem Invocation.entryMemory {base : Addr} (call : Invocation base) : PowerEntryMemory call.cpu := by
  have frame := call.stack.slice 64 176 (by decide) (by decide) (by decide)
  rw [stack_pointer call.cpu 64 176 (by decide)] at frame
  exact ⟨call.entry.symm ▸ call.text, call.entry.symm ▸ call.even, frame,
    word_of_region call.cpu rfl call.inputRAM call.inputAligned call.inputRead⟩

theorem Invocation.exponentWords {base : Addr} (call : Invocation base) :
    ∀ i : Fin 4, ExponentWordMemory call.cpu (call.cpu.reg 11#5 + BitVec.ofNat 64 (8 * i.val)) :=
  word_of_region call.cpu rfl call.exponentRAM call.exponentAligned call.exponentRead

end Crypto.Ed25519.FePow.RISCV64
