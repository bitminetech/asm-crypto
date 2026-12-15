import Proofs.Secp256k1LiftX.RISCVStorage
import Proofs.Secp256k1LiftX.Operands

namespace Crypto.Secp256k1.LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

def opened (s : CPU) := execute enter s
def keyTag (s : CPU) := s.mem.read8 (inputBuffer s).base
def keyX (s : CPU) := coordinateNumber s.mem (inputBuffer s).base

structure Registers (base : BitVec 64) (s u : CPU) : Prop where
  stack : u.reg 2 = (localsArea s).base
  input : u.reg 18 = (inputBuffer s).base
  output : u.reg 9 = (outputBuffer s).base
  pool : u.reg 27 = (modulusTable base).base
  tag : u.reg 19 = (keyTag s).setWidth 64

structure Engine (base : BitVec 64) (s u : CPU) (known : SlotValues) : Prop where
  regs : Registers base s u
  frame : (storage base s).Frame u.mem s.mem (opened s).mem
  holds : (work s).Holds u.mem known

theorem Invocation.initial_constants {base : BitVec 64} {s : CPU} (c : Invocation base s) :
    (storage base s).Constants s.mem := by
  exact ⟨c.primeWord,c.inverseWord,c.oneWord,c.rSquared,c.sevenWord,c.exponentWord⟩

theorem Invocation.constants {base : BitVec 64} {s : CPU} (c : Invocation base s) {u : CPU} {k} (e : Engine base s u k) :
    (storage base s).Constants u.mem :=
  e.frame.unchanged.transfer c.storage_valid c.initial_constants

variable {base : BitVec 64} {s u v : CPU}

theorem Registers.local_slot (h : Registers base s u) (slot : Slot) :
    slotAddress u slot = ((work s).slot slot).base := by
  cases slot <;> simp only [slotAddress, Slot.owner, Slot.offset, h.stack, h.output] <;> rfl

theorem Registers.argument (h : Registers base s u) (i : CallIndex)
    (site : u.pc = base + BitVec.ofNat 64 (argumentOffset i)) :
    argumentValue u (plan i).right = ((storage base s).operand (plan i).right).base := by
  have valid : ∀ j : CallIndex, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by decide +kernel
  rcases valid i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [plan,argumentValue,h.local_slot,site,h.pool,BitVec.add_assoc] <;> rfl

structure Addresses (base : BitVec 64) (s v : CPU) (i : CallIndex) : Prop where
  left : v.reg 10 = ((work s).slot (plan i).left).base
  right : v.reg 11 = ((storage base s).operand (plan i).right).base
  table : v.reg 12 = (modulusTable base).base
  result : v.reg 13 = ((work s).slot (plan i).result).base

theorem Registers.addresses (h : Registers base s u) (i : CallIndex)
    (site : u.pc = base + BitVec.ofNat 64 (argumentOffset i)) (entered : EnteredCall i base u v) :
    Addresses base s v i :=
  ⟨entered.left.trans (h.local_slot _),entered.right.trans (h.argument i site),
    entered.constants.trans h.pool,entered.target.trans (h.local_slot _)⟩

theorem locals_base (s : CPU) :
    (localsArea s).base = s.reg 2 - 304#64 := by
  unfold localsArea stackBuffer
  rw [stackRegion_slice _ _ _ _ (by decide)]

end Crypto.Secp256k1.LiftX.RISCV64
