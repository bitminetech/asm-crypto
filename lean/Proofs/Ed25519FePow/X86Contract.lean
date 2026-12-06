import Proofs.Ed25519FePow.X86Loop
import Proofs.ARM64.ImportedCallerEntry

namespace Crypto.Ed25519.FePow.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Crypto.Ed25519.PublicKey.X86_64 (FieldReadBytes FieldWriteBytes fieldImage fieldLoaded fieldAt nativeLoaded)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority savedBase)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (CodeAuthority callerStack)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open EthLib.Base.ByteOrder (ofLE)

def codeRegion (base : Val) : Region := ⟨base, byteLength powerImage⟩
def multiplierRegion (base : Val) : Region := ⟨base + 368#64, byteLength (fieldImage .mul)⟩
def stackRegion (s : Cpu) : Region := ⟨s.regs.get .rsp - 200#64, 200⟩
def returnRegion (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def inputRegion (s : Cpu) : Region := ⟨s.regs.get .rdi, 32⟩
def exponentRegion (s : Cpu) : Region := ⟨s.regs.get .rsi, 32⟩
def outputRegion (s : Cpu) : Region := ⟨s.regs.get .rdx, 32⟩

def scope (base : Val) (s : Cpu) : BorrowScope where
  shared p := (codeRegion base).Contains p ∨ (multiplierRegion base).Contains p ∨
    (returnRegion s).Contains p ∨ (inputRegion s).Contains p ∨ (exponentRegion s).Contains p
  exclusive p := (stackRegion s).Contains p ∨ (outputRegion s).Contains p

structure Invocation (base : Val) where
  cpu : Cpu
  auth : Authority
  entry : cpu.rip = base
  live : cpu.ms = none
  text : loaded powerImage base cpu
  code : CodeAuthority powerImage base auth
  mulText : fieldLoaded .mul (base + 368#64) cpu
  mulCode : CodeAuthority (fieldImage .mul) (base + 368#64) auth
  codeValid : (codeRegion base).Valid
  multiplierValid : (multiplierRegion base).Valid
  inputValid : (inputRegion cpu).Valid
  exponentValid : (exponentRegion cpu).Valid
  outputValid : (outputRegion cpu).Valid
  returnValid : (returnRegion cpu).Valid
  inputAligned : (inputRegion cpu).base.toNat % 8 = 0
  exponentAligned : (exponentRegion cpu).base.toNat % 8 = 0
  outputAligned : (outputRegion cpu).base.toNat % 8 = 0
  stackFits : 200 ≤ (cpu.regs.get .rsp).toNat
  returnPC : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  exponentFits : ofLE (fieldAt cpu (cpu.regs.get .rsi)) < 2 ^ 255
  stackInput : (stackRegion cpu).Disjoint (inputRegion cpu)
  stackExponent : (stackRegion cpu).Disjoint (exponentRegion cpu)
  stackOutput : (stackRegion cpu).Disjoint (outputRegion cpu)
  stackReturn : (stackRegion cpu).Disjoint (returnRegion cpu)
  outputReturn : (outputRegion cpu).Disjoint (returnRegion cpu)
  stackCode : (stackRegion cpu).Disjoint (codeRegion base)
  stackMultiplier : (stackRegion cpu).Disjoint (multiplierRegion base)
  outputCode : (outputRegion cpu).Disjoint (codeRegion base)
  outputMultiplier : (outputRegion cpu).Disjoint (multiplierRegion base)
  stackRead : FieldReadBytes auth (stackRegion cpu).base 200
  stackWrite : FieldWriteBytes auth (stackRegion cpu).base 200
  returnRead : FieldReadBytes auth (returnRegion cpu).base 8
  inputRead : FieldReadBytes auth (inputRegion cpu).base 32
  exponentRead : FieldReadBytes auth (exponentRegion cpu).base 32
  outputWrite : FieldWriteBytes auth (outputRegion cpu).base 32
  permissions : ScopedAuthority (scope base cpu) auth

structure SamePublic {base : Val} (a b : Invocation base) : Prop where
  stack : a.cpu.regs.get .rsp = b.cpu.regs.get .rsp
  source : a.cpu.regs.get .rdi = b.cpu.regs.get .rdi
  exponentAddress : a.cpu.regs.get .rsi = b.cpu.regs.get .rsi
  destination : a.cpu.regs.get .rdx = b.cpu.regs.get .rdx
  returnAddress : a.cpu.mem.readSize .q (a.cpu.regs.get .rsp) = b.cpu.mem.readSize .q (b.cpu.regs.get .rsp)
  exponent : fieldAt a.cpu (a.cpu.regs.get .rsi) = fieldAt b.cpu (b.cpu.regs.get .rsi)

theorem Invocation.stack_valid {base : Val} (call : Invocation base) : (stackRegion call.cpu).Valid := by
  have fits : 200#64 ≤ call.cpu.regs.get .rsp := call.stackFits
  change (call.cpu.regs.get .rsp - 200#64).toNat + 200 ≤ 2 ^ 64
  rw [BitVec.toNat_sub_of_le fits]
  change (call.cpu.regs.get .rsp).toNat - 200 + 200 ≤ 2 ^ 64
  have upper := (call.cpu.regs.get .rsp).isLt
  change 200 ≤ (call.cpu.regs.get .rsp).toNat at fits
  omega

theorem stack_pointer (s : Cpu) (off distance : Nat) (total : off + distance = 200) :
    (stackRegion s).base + BitVec.ofNat 64 off = s.regs.get .rsp - BitVec.ofNat 64 distance := by
  change s.regs.get .rsp - 200#64 + BitVec.ofNat 64 off = _
  have sum : (200#64 : Val) = BitVec.ofNat 64 distance + BitVec.ofNat 64 off := by
    rw [← BitVec.ofNat_add, Nat.add_comm, total]
  rw [sum, ← BitVec.sub_sub, BitVec.sub_add_cancel]

def Invocation.stackAuthority {base : Val} (call : Invocation base) : Authority :=
  {call.auth with writable := fun p => call.auth.writable p ∧ (stackRegion call.cpu).Contains p}

theorem Invocation.entryMemory {base : Val} (call : Invocation base) :
    EntryMemory base call.stackAuthority call.cpu := by
  let s := call.cpu
  refine ⟨call.text, ⟨call.code.code, fun p x w => call.code.separate p x w.1⟩, call.entry, call.live, ?_, call.inputRead⟩
  intro j bound
  have localFrame : callerStack s 72#64 = (stackRegion s).base + 80#64 := by
    rw [stack_pointer s 80 120 (by decide)]
    unfold callerStack
    rw [BitVec.sub_sub]
    rfl
  rw [localFrame, BitVec.add_assoc, ← BitVec.ofNat_add]
  have inside : 80 + j < (stackRegion s).bytes := by change 80 + j < 200; omega
  have grant := call.stackWrite (80 + j) inside
  exact ⟨grant.1, grant.2, caller_region_contains_offset _ call.stack_valid _ inside⟩

theorem Invocation.entry_loop_memory {base : Val} (call : Invocation base)
    (front : EntryRun base call.stackAuthority call.cpu) :
    LoopMemory base call.auth (powerEntered call.cpu) := by
  let s := call.cpu
  obtain ⟨_, trace⟩ := front.path.linked
  have localFrame : callerStack s 72#64 = (stackRegion s).base + 80#64 := by
    rw [stack_pointer s 80 120 (by decide)]
    unfold callerStack
    rw [BitVec.sub_sub]
    rfl
  have sp : (powerEntered s).regs.get .rsp = (stackRegion s).base + 80#64 := front.stack.trans localFrame
  have work : (powerEntered s).regs.get .rsp - 80#64 = (stackRegion s).base := by
    rw [sp, BitVec.add_sub_cancel]
  have original := call.mulText
  rw [nativeLoaded] at original
  have setup : CodeAuthority (fieldImage .mul) (base + 368#64) call.stackAuthority :=
    ⟨call.mulCode.code, fun p x w => call.mulCode.separate p x w.1⟩
  have child := trace.keeps_text original setup
  rw [← nativeLoaded] at child
  refine ⟨front.text, call.code, child, call.mulCode, ?_, ?_, ?_, ?_⟩
  · intro j fit
    rw [sp, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact call.stackRead (80 + j) (by omega)
  · intro j fit
    rw [sp, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact call.stackWrite (80 + j) (by omega)
  · rw [work]
    intro j fit
    exact call.stackRead j (by omega)
  · rw [work]
    intro j fit
    exact call.stackWrite j (by omega)

theorem stack_slice_outside {base p : Val} (call : Invocation base)
    (outside : ¬(stackRegion call.cpu).Contains p) (off count : Nat)
    (nonempty : 0 < count) (fits : off + count ≤ 200) :
    count ≤ (p - ((stackRegion call.cpu).base + BitVec.ofNat 64 off)).toNat := by
  let stack := stackRegion call.cpu
  let start := stack.base + BitVec.ofNat 64 off
  let slice : Region := ⟨start, count⟩
  have extent : stack.base.toNat + 200 ≤ 2 ^ 64 := call.stack_valid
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
  change stack.base.toNat ≤ p.toNat ∧ p.toNat < stack.base.toNat + 200
  change start.toNat ≤ p.toNat ∧ p.toNat < start.toNat + count at member
  rw [address] at member
  omega

theorem Invocation.inputApart {base : Val} (call : Invocation base) : InputApart call.cpu := by
  let s := call.cpu
  have apart (i : Fin 32) : ¬(stackRegion s).Contains (s.regs.get .rdi + BitVec.ofNat 64 i.val) :=
    fun p => call.stackInput _ ⟨p, caller_region_contains_offset _ call.inputValid _ i.isLt⟩
  refine ⟨?_, ?_⟩
  · intro i
    have gap := stack_slice_outside call (apart i) 152 48 (by decide) (by decide)
    rw [stack_pointer s 152 48 (by decide)] at gap
    exact gap
  · intro i
    have gap := stack_slice_outside call (apart i) 80 32 (by decide) (by decide)
    rw [stack_pointer s 80 120 (by decide)] at gap
    unfold callerStack
    rw [BitVec.sub_sub]
    exact gap

theorem Invocation.entry_loop_table {base : Val} (call : Invocation base)
    (front : EntryRun base call.stackAuthority call.cpu) :
    ExponentTable (loopAuthority call.auth ((powerEntered call.cpu).regs.get .rsp)) (powerEntered call.cpu)
      (ofLE (fieldAt call.cpu (call.cpu.regs.get .rsi))) := by
  let s := call.cpu
  let initialized := powerEntered s
  have shape := setup_from_caller s call.live call.inputApart
  obtain ⟨_, path⟩ := front.path.linked
  have absent (j : Nat) (bound : j < 32) :
      ¬(stackRegion s).Contains (s.regs.get .rsi + BitVec.ofNat 64 j) :=
    fun h => call.stackExponent _ ⟨h, caller_region_contains_offset _ call.exponentValid _ bound⟩
  have sp : initialized.regs.get .rsp = (stackRegion s).base + 80#64 := by
    rw [front.stack, stack_pointer s 80 120 (by decide)]
    unfold callerStack
    rw [BitVec.sub_sub]
    rfl
  have scratch : initialized.regs.get .rsp - 80#64 = (stackRegion s).base := by
    rw [sp, BitVec.add_sub_cancel]
  refine ⟨shape.table.symm ▸ call.exponentRead, ?_, ?_⟩
  · intro j bound store
    have delta := store.2
    rw [show initialized.regs.get .r13 = _ from shape.table, scratch] at delta
    have stackOutside : 200 ≤ (s.regs.get .rsi + BitVec.ofNat 64 j - (stackRegion s).base).toNat :=
      caller_outside_delta (stackRegion s) call.stack_valid _ (absent j bound)
    omega
  · intro i
    rw [show initialized.regs.get .r13 = _ from shape.table, ← exponent_read s (s.regs.get .rsi) i,
      byteView_read64, byteView_read64]
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply congrArg (fun v : BitVec 8 => some (none, v))
    exact path.keeps_unwritable _ (fun writable => absent _ (by have := i.isLt; have := j.isLt; omega) writable.2)

end Crypto.Ed25519.FePow.X86_64
