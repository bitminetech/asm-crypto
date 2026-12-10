import Proofs.BlsFpPow.RISCVStandardSeeds
import Proofs.BlsFpPow.RISCVStandardSerial
import Proofs.BlsFpPow.Storage
import Proofs.BlsFpMul.RISCVStandardInvocation

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Memory Access)
open Crypto.RISCV64.SailPort (RAMWindow ChunkCodePlacement)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256 (regionSlice stackRegion stackRegion_valid regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions permitted_access_borrow)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read caller_region_write)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpNeg (modulus modulusWords)

def inputArea (s : CPU) : Region := ⟨s.reg 10#5, 48⟩
def outputArea (s : CPU) : Region := ⟨s.reg 12#5, 48⟩
def exponentArea (s : CPU) : Region := ⟨s.reg 11#5, 48⟩
def oneArea (base : Addr) : Region := ⟨oneAddress base, 48⟩
def wrapperArea (base : Addr) : Region := ⟨base, byteLength Crypto.BlsFpPow.Standard.riscvInstructions + 2⟩
def childArea (base : Addr) : Region := Crypto.BlsFpMul.RISCV64.StandardCall.codeRegion (calleeBase base)
def poolArea (base : Addr) : Region := ⟨calleeBase base + BitVec.ofNat 64 Crypto.BlsFpMul.Standard.riscvModulusOffset, 56⟩
def fullStack (s : CPU) : Region := stackRegion (s.reg 2#5) 1008
def saveArea (s : CPU) : Region := regionSlice (fullStack s) 896 112
def childStack (s : CPU) : Region := regionSlice (fullStack s) 0 80

abbrev Slot := Fin 17
def slot (s : CPU) (i : Slot) : Region := regionSlice (fullStack s) (80 + 48 * i.val) 48

def scope (base : Addr) (s : CPU) : BorrowScope where
  shared p := (wrapperArea base).Contains p ∨ (childArea base).Contains p ∨
    (poolArea base).Contains p ∨ (oneArea base).Contains p ∨ (exponentArea s).Contains p ∨
    ((inputArea s).Contains p ∧ ¬(outputArea s).Contains p)
  exclusive p := (outputArea s).Contains p ∨ (fullStack s).Contains p

structure Window (r : Region) : Prop where
  extent : r.Valid
  aligned : r.base.toNat % 8 = 0
  ram : RAMWindow r.base r.bytes

structure Invocation (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  wrapper : Code base cpu
  product : Crypto.Poly1305.RISCV64.loaded Crypto.BlsFpMul.Standard.riscvInstructions (calleeBase base) cpu
  wrapperPlacement : ChunkCodePlacement Crypto.BlsFpPow.Standard.riscvInstructions base cpu.mem
  childPlacement : ChunkCodePlacement Crypto.BlsFpMul.Standard.riscvInstructions (calleeBase base) cpu.mem
  codeAligned : base.toNat % 2 = 0
  childAligned : (calleeBase base).toNat % 2 = 0
  linkAligned : (cpu.reg 1#5).toNat % 2 = 0
  stackAligned : (cpu.reg 2#5).toNat % 16 = 0
  stackAvailable : 1008 ≤ (cpu.reg 2#5).toNat
  stackRAM : RAMWindow (fullStack cpu).base 1008
  input : Window (inputArea cpu)
  output : Window (outputArea cpu)
  exponent : Window (exponentArea cpu)
  pool : Window (poolArea base)
  one : Window (oneArea base)
  aliases : (outputArea cpu).Disjoint (inputArea cpu)
  stackInput : (fullStack cpu).Disjoint (inputArea cpu)
  stackOutput : (fullStack cpu).Disjoint (outputArea cpu)
  stackExponent : (fullStack cpu).Disjoint (exponentArea cpu)
  stackPool : (fullStack cpu).Disjoint (poolArea base)
  stackOne : (fullStack cpu).Disjoint (oneArea base)
  outputExponent : (outputArea cpu).Disjoint (exponentArea cpu)
  outputPool : (outputArea cpu).Disjoint (poolArea base)
  outputOne : (outputArea cpu).Disjoint (oneArea base)
  separated : ∀ p, (scope base cpu).exclusive p → ¬(scope base cpu).shared p
  readableInput : ∀ p, (inputArea cpu).Contains p → cpu.mem.canRead p 1 = true
  readableExponent : ∀ p, (exponentArea cpu).Contains p → cpu.mem.canRead p 1 = true
  readablePool : ∀ p, (poolArea base).Contains p → cpu.mem.canRead p 1 = true
  readableOne : ∀ p, (oneArea base).Contains p → cpu.mem.canRead p 1 = true
  readableStack : ∀ p, (fullStack cpu).Contains p → cpu.mem.canRead p 1 = true
  writableStack : ∀ p, (fullStack cpu).Contains p → cpu.mem.canWrite p 1 = true
  writableOutput : ∀ p, (outputArea cpu).Contains p → cpu.mem.canWrite p 1 = true
  matchingPool : readLimbs cpu.mem (poolArea base).base = modulusWords
  matchingInverse : cpu.mem.read64 ((poolArea base).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  matchingOne : (readLimbs cpu.mem (oneArea base).base).value = montgomeryOne
  canonical : (readLimbs cpu.mem (inputArea cpu).base).value < modulus
  permissions : ScopedPermissions (scope base cpu) cpu.mem

theorem Invocation.stack_valid {base : Addr} (c : Invocation base) : (fullStack c.cpu).Valid :=
  stackRegion_valid _ _ c.stackAvailable

theorem slot_valid {base : Addr} (c : Invocation base) (i : Slot) : (slot c.cpu i).Valid :=
  regionSlice_valid _ _ _ c.stack_valid (by change 80 + 48 * i.val + 48 ≤ 1008; have := i.isLt; omega)

theorem slot_in_stack {base : Addr} (c : Invocation base) (i : Slot) {p : Addr}
    (contains : (slot c.cpu i).Contains p) : (fullStack c.cpu).Contains p :=
  regionSlice_inside _ _ _ c.stack_valid (by change 80 + 48 * i.val + 48 ≤ 1008; have := i.isLt; omega) _ contains

theorem slot_separate {base : Addr} (c : Invocation base) (i j : Slot) (order : i.val < j.val) :
    (slot c.cpu i).Disjoint (slot c.cpu j) :=
  regionSlices_disjoint _ _ _ _ _ c.stack_valid (by omega) (by change 80 + 48 * j.val + 48 ≤ 1008; have := j.isLt; omega)

theorem slot_address (s : CPU) (i : Slot) : (slot s i).base = localBase s + BitVec.ofNat 64 (48 * i.val) := by
  change s.reg 2#5 - 1008#64 + BitVec.ofNat 64 (80 + 48 * i.val) =
    s.reg 2#5 - 928#64 + BitVec.ofNat 64 (48 * i.val)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  bv_omega

theorem Serial.borrowed {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : Serial base s events t) {scope : BorrowScope} (perms : ScopedPermissions scope s.mem) :
    ∀ group ∈ events, ∀ a ∈ group, CallAccess scope (Crypto.RISCV64.memoryEvent a) := by
  induction run with
  | nil => simp
  | @step s out op off later _ _ _ _ operands _ ih =>
    intro group membership a found
    rcases List.mem_cons.mp membership with rfl | remaining
    · exact permitted_access_borrow perms a (List.all_eq_true.mp operands.permitted a found)
    · exact ih (perms.preserved (op.permissions s)) group remaining a found

end Crypto.BlsFpPow.RISCV64.Standard
