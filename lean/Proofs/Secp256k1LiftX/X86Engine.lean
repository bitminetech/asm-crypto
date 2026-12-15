import Proofs.Secp256k1LiftX.X86Storage
import Proofs.Secp256k1LiftX.Operands

namespace Crypto.Secp256k1.LiftX.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

def opened (s : Cpu) := execute enter s
def keyTag (s : Cpu) := (byteView s.mem).read8 (inputBuffer s).base
def keyX (s : Cpu) := coordinateNumber (byteView s.mem) (inputBuffer s).base

structure Registers (base : BitVec 64) (s u : Cpu) : Prop where
  stack : u.regs.get .rsp = (localsArea s).base
  input : u.regs.get .rbp = (inputBuffer s).base
  output : u.regs.get .rbx = (outputBuffer s).base
  pool : u.regs.get .r15 = (modulusTable base).base
  tag : u.regs.get .r12 = (keyTag s).setWidth 64
  live : u.ms = none

structure Engine (base : BitVec 64) (s u : Cpu) (known : SlotValues) : Prop where
  regs : Registers base s u
  frame : (storage base s).Frame (byteView u.mem) (byteView s.mem) (byteView (opened s).mem)
  holds : (work s).Holds (byteView u.mem) known

theorem native_read_view (m : Mem) (p : Val) :
    readLimbs m p = Crypto.P256.ModAdd.ARM64.readLimbs (byteView m) p := by
  simp only [readLimbs,Crypto.P256.ModAdd.ARM64.readLimbs,byteView_read64]

theorem Invocation.initial_constants {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) :
    (storage base s).Constants (byteView s.mem) := by
  constructor
  · rw [← native_read_view]; exact c.primeWord
  · rw [← byteView_read64]; exact c.inverseWord
  · rw [← native_read_view]; exact c.oneWord
  · rw [← native_read_view]; exact c.rSquared
  · rw [← native_read_view]; exact c.sevenWord
  · rw [← native_read_view]; exact c.exponentWord

theorem Invocation.constants {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) {u : Cpu} {k} (e : Engine base s u k) :
    (storage base s).Constants (byteView u.mem) :=
  e.frame.unchanged.transfer c.storage_valid c.initial_constants

variable {base : BitVec 64} {s u v : Cpu}

theorem Registers.local_slot (h : Registers base s u) (slot : Slot) :
    slotAddress u slot = ((work s).slot slot).base := by
  cases slot <;> simp only [slotAddress, Slot.owner, Slot.offset, h.stack, h.output] <;> rfl

theorem Registers.argument (h : Registers base s u) (i : CallIndex)
    (site : u.rip = base + BitVec.ofNat 64 (argumentOffset i)) :
    argumentValue u (plan i).right = ((storage base s).operand (plan i).right).base := by
  have valid : ∀ j : CallIndex, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by decide +kernel
  rcases valid i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [plan,argumentValue,h.local_slot,site,h.pool,BitVec.add_assoc] <;> rfl

structure Addresses (base : BitVec 64) (s v : Cpu) (i : CallIndex) : Prop where
  left : v.regs.get .rdi = ((work s).slot (plan i).left).base
  right : v.regs.get .rsi = ((storage base s).operand (plan i).right).base
  table : v.regs.get .rdx = (modulusTable base).base
  result : v.regs.get .rcx = ((work s).slot (plan i).result).base

theorem Registers.addresses (h : Registers base s u) (i : CallIndex)
    (site : u.rip = base + BitVec.ofNat 64 (argumentOffset i)) (entered : EnteredCall i base u v) :
    Addresses base s v i :=
  ⟨entered.left.trans (h.local_slot _),entered.right.trans (h.argument i site),
    entered.constants.trans h.pool,entered.target.trans (h.local_slot _)⟩

theorem locals_base (s : Cpu) :
    (localsArea s).base = s.regs.get .rsp - 248#64 := by
  unfold localsArea stackBuffer
  rw [stackRegion_slice _ _ _ _ (by decide)]

end Crypto.Secp256k1.LiftX.X86_64
