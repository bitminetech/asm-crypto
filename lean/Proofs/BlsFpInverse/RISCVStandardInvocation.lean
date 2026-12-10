import Proofs.BlsFpInverse.RISCVStandardEntry
import Proofs.BlsFpPow.RISCVStandardAuthority
import Reference.BlsFpInverse

namespace Crypto.BlsFpInverse.RISCV64.Standard

open Crypto.BlsFpInverse.Standard

open Crypto.Baseline (BorrowScope Region)
open Crypto.RISCV64 (Addr CPU Reg)
open Crypto.RISCV64.SailPort (ChunkCodePlacement RAMWindow)
open Crypto.Poly1305.RISCV64 (loaded)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.BlsFpPow.RISCV64.Standard (Window)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpNeg (modulus modulusWords)

set_option maxRecDepth 18000
set_option maxHeartbeats 2500000

def inputArea (s : CPU) : Region := ⟨s.reg 10#5, 48⟩
def outputArea (s : CPU) : Region := ⟨s.reg 11#5, 48⟩
def frame (s : CPU) : Region := stackRegion (s.reg 2#5) 1120
def savedArea (s : CPU) : Region := regionSlice (frame s) 1008 104
def exponentArea (base : Addr) : Region := ⟨base + BitVec.ofNat 64 riscvExponentDelta, 48⟩
def inverseArea (base : Addr) : Region := ⟨base, byteLength riscvInstructions + 2⟩
def powerArea (base : Addr) : Region := Crypto.BlsFpPow.RISCV64.Standard.wrapperArea (powAt base)
def productArea (base : Addr) : Region := Crypto.BlsFpPow.RISCV64.Standard.childArea (powAt base)
def poolArea (base : Addr) : Region := Crypto.BlsFpPow.RISCV64.Standard.poolArea (powAt base)
def oneArea (base : Addr) : Region := Crypto.BlsFpPow.RISCV64.Standard.oneArea (powAt base)
def productAt (base : Addr) : Addr := Crypto.BlsFpPow.RISCV64.Standard.calleeBase (powAt base)
def inputValue (s : CPU) : Nat := (readLimbs s.mem (inputArea s).base).value

def scope (base : Addr) (s : CPU) : BorrowScope where
  shared p := (inverseArea base).Contains p ∨ (powerArea base).Contains p ∨
    (productArea base).Contains p ∨ (poolArea base).Contains p ∨
    (oneArea base).Contains p ∨ (exponentArea base).Contains p ∨ (inputArea s).Contains p
  exclusive p := (outputArea s).Contains p ∨ (frame s).Contains p

structure Invocation (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  codeAligned : base.toNat % 2 = 0
  inverseCode : loaded riscvInstructions base cpu
  inversePlacement : ChunkCodePlacement riscvInstructions base cpu.mem
  powerCode : Crypto.BlsFpPow.RISCV64.Standard.Code (powAt base) cpu
  powerPlacement : ChunkCodePlacement Crypto.BlsFpPow.Standard.riscvInstructions (powAt base) cpu.mem
  productCode : loaded Crypto.BlsFpMul.Standard.riscvInstructions (productAt base) cpu
  productPlacement : ChunkCodePlacement Crypto.BlsFpMul.Standard.riscvInstructions (productAt base) cpu.mem
  returnAligned : (cpu.reg 1#5).toNat % 2 = 0
  stackAligned : (cpu.reg 2#5).toNat % 16 = 0
  stackAvailable : 1120 ≤ (cpu.reg 2#5).toNat
  stackRAM : RAMWindow (frame cpu).base 1120
  input : Window (inputArea cpu)
  output : Window (outputArea cpu)
  literal : Window (exponentArea base)
  pool : Window (poolArea base)
  one : Window (oneArea base)
  disjoint : (outputArea cpu).Disjoint (inputArea cpu)
  stackInput : (frame cpu).Disjoint (inputArea cpu)
  stackOutput : (frame cpu).Disjoint (outputArea cpu)
  separated : ∀ p, (scope base cpu).exclusive p → ¬(scope base cpu).shared p
  inputRead : ∀ p, (inputArea cpu).Contains p → cpu.mem.canRead p 1 = true
  stackRead : ∀ p, (frame cpu).Contains p → cpu.mem.canRead p 1 = true
  stackWrite : ∀ p, (frame cpu).Contains p → cpu.mem.canWrite p 1 = true
  outputWrite : ∀ p, (outputArea cpu).Contains p → cpu.mem.canWrite p 1 = true
  exponentRead : ∀ p, (exponentArea base).Contains p → cpu.mem.canRead p 1 = true
  oneRead : ∀ p, (oneArea base).Contains p → cpu.mem.canRead p 1 = true
  poolRead : ∀ p, (poolArea base).Contains p → cpu.mem.canRead p 1 = true
  exponentMatch : (readLimbs cpu.mem (exponentArea base).base).value =
    EthLib.Cryptography.Bls.Fp.modulus - 2
  oneMatch : (readLimbs cpu.mem (oneArea base).base).value = Crypto.BlsFpPow.montgomeryOne
  poolMatch : readLimbs cpu.mem (poolArea base).base = modulusWords
  inverseMatch : cpu.mem.read64 ((poolArea base).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  inputReduced : inputValue cpu < modulus

theorem Invocation.frame_valid {base : Addr} (c : Invocation base) : (frame c.cpu).Valid :=
  stackRegion_valid _ _ c.stackAvailable

theorem saved_base (s : CPU) : (savedArea s).base = s.reg 2#5 - 112#64 := by
  change s.reg 2#5 - 1120#64 + 1008#64 = s.reg 2#5 - 112#64
  bv_omega

theorem pc_reg (s : CPU) (pc : Addr) (r : Reg) :
    ({s with pc := pc} : CPU).reg r = s.reg r := rfl

theorem power_reg (s : CPU) (r : Reg) (kept : r ≠ 1#5) : (powerEntry s).reg r = (entered s).reg r := by
  rw [powerEntry, pc_reg]
  rw [Crypto.RISCV64.reg_put, if_neg kept]
  split
  · rename_i zero
    rw [zero]
    exact (Crypto.RISCV64.reg_zero _).symm
  · rfl

theorem power_input (s : CPU) : Crypto.BlsFpPow.RISCV64.Standard.inputArea (powerEntry s) = inputArea s := by
  unfold Crypto.BlsFpPow.RISCV64.Standard.inputArea
  rw [power_reg _ _ (by decide), (prepare s).input]
  rfl

theorem power_output (s : CPU) : Crypto.BlsFpPow.RISCV64.Standard.outputArea (powerEntry s) = outputArea s := by
  unfold Crypto.BlsFpPow.RISCV64.Standard.outputArea
  rw [power_reg _ _ (by decide), (prepare s).output]
  rfl

theorem power_exponent {base : Addr} (c : Invocation base) :
    Crypto.BlsFpPow.RISCV64.Standard.exponentArea (powerEntry c.cpu) = exponentArea base := by
  unfold Crypto.BlsFpPow.RISCV64.Standard.exponentArea
  rw [power_reg _ _ (by decide), (prepare c.cpu).exponent, c.pc]
  rfl

theorem power_stack (s : CPU) : (powerEntry s).reg 2#5 = s.reg 2#5 - 112#64 :=
  (power_reg s 2 (by decide)).trans (prepare s).stack

theorem power_frame (s : CPU) :
    Crypto.BlsFpPow.RISCV64.Standard.fullStack (powerEntry s) = regionSlice (frame s) 0 1008 := by
  unfold Crypto.BlsFpPow.RISCV64.Standard.fullStack
  rw [power_stack]
  change Region.mk (s.reg 2#5 - 112#64 - 1008#64) 1008 =
    Region.mk (s.reg 2#5 - 1120#64 + 0#64) 1008
  congr 1
  bv_omega

theorem power_spill_inside {base : Addr} (c : Invocation base) :
    ∀ p, (Crypto.BlsFpPow.RISCV64.Standard.fullStack (powerEntry c.cpu)).Contains p → (frame c.cpu).Contains p := by
  rw [power_frame]
  exact regionSlice_inside _ _ _ c.frame_valid (by change 0 + 1008 ≤ 1120; decide)

end Crypto.BlsFpInverse.RISCV64.Standard
