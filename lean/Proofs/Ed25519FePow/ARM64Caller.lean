import Proofs.Ed25519FePow.ARM64RoundValue
import Proofs.ARM64.ImportedCallerEntry

namespace Crypto.Ed25519.FePow.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_read caller_region_write)
open Crypto.X25519.Mul.ARM64 (scratch StackRead StackWrite)

def stackBound : Nat := 256
def stackArea (s : State) : Region := ⟨s.sp - 256#64, stackBound⟩
def wrapperArea (base : Word) : Region := ⟨base, 200⟩
def productArea (base : Word) : Region := ⟨base + BitVec.ofNat 64 multiplierOffset, 608⟩
def inputArea (s : State) : Region := ⟨s.readReg64 .x0, 32⟩
def exponentArea (s : State) : Region := ⟨s.readReg64 .x1, 32⟩
def outputArea (s : State) : Region := ⟨s.readReg64 .x2, 32⟩

def borrow (base : Word) (s : State) : BorrowScope where
  shared p := (wrapperArea base).Contains p ∨ (productArea base).Contains p ∨
    (inputArea s).Contains p ∨ (exponentArea s).Contains p
  exclusive p := (stackArea s).Contains p ∨ (outputArea s).Contains p

structure Call (base : Word) where
  cpu : State
  entry : cpu.pc = base
  running : cpu.status = .Running
  wrapper : (powerProgram base).CodeLoaded cpu.mem
  multiplier : (Crypto.Ed25519.FeMul.ARM64.image (productArea base).base).CodeLoaded cpu.mem
  wrapperValid : (wrapperArea base).Valid
  productValid : (productArea base).Valid
  inputValid : (inputArea cpu).Valid
  exponentValid : (exponentArea cpu).Valid
  outputValid : (outputArea cpu).Valid
  inputAligned : (inputArea cpu).base.toNat % 8 = 0
  exponentAligned : (exponentArea cpu).base.toNat % 8 = 0
  outputAligned : (outputArea cpu).base.toNat % 8 = 0
  stackAligned : cpu.spAligned = true
  stackFits : stackBound ≤ cpu.sp.toNat
  returnAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  exponentFits : EthLib.Base.ByteOrder.ofLE (fieldAt cpu (exponentArea cpu).base) < 2 ^ 255
  stackWrapper : (stackArea cpu).Disjoint (wrapperArea base)
  stackMultiplier : (stackArea cpu).Disjoint (productArea base)
  stackInput : (stackArea cpu).Disjoint (inputArea cpu)
  stackExponent : (stackArea cpu).Disjoint (exponentArea cpu)
  stackOutput : (stackArea cpu).Disjoint (outputArea cpu)
  outputWrapper : (outputArea cpu).Disjoint (wrapperArea base)
  outputMultiplier : (outputArea cpu).Disjoint (productArea base)
  outputInput : (outputArea cpu).Disjoint (inputArea cpu)
  outputExponent : (outputArea cpu).Disjoint (exponentArea cpu)
  inputRead : ∀ p, (inputArea cpu).Contains p → cpu.mem.canRead p 1 = true
  exponentRead : ∀ p, (exponentArea cpu).Contains p → cpu.mem.canRead p 1 = true
  outputWrite : ∀ p, (outputArea cpu).Contains p → cpu.mem.canWrite p 1 = true
  stackRead : ∀ p, (stackArea cpu).Contains p → cpu.mem.canRead p 1 = true
  stackWrite : ∀ p, (stackArea cpu).Contains p → cpu.mem.canWrite p 1 = true

theorem Call.stack_valid {base : Word} (c : Call base) : (stackArea c.cpu).Valid := by
  have fits : 256#64 ≤ c.cpu.sp := c.stackFits
  change (c.cpu.sp - 256#64).toNat + 256 ≤ 2 ^ 64
  rw [BitVec.toNat_sub_of_le fits]
  have limit := c.cpu.sp.isLt
  change 256 ≤ c.cpu.sp.toNat at fits
  change c.cpu.sp.toNat - 256 + 256 ≤ 2 ^ 64
  omega

structure RoundStack {base : Word} (c : Call base) (s : State) : Prop where
  position : s.sp = c.cpu.sp - 192#64
  aligned : s.spAligned = true
  read : ∀ p, (stackArea c.cpu).Contains p → s.mem.canRead p 1 = true
  write : ∀ p, (stackArea c.cpu).Contains p → s.mem.canWrite p 1 = true

private theorem local_base {base : Word} {c : Call base} {s : State} (stack : RoundStack c s) :
    s.sp = (stackArea c.cpu).base + 64#64 := by
  rw [stack.position]
  change c.cpu.sp - 192#64 = c.cpu.sp - 256#64 + 64#64
  bv_omega

theorem RoundStack.mulGrants {base : Word} {c : Call base} {s : State}
    (stack : RoundStack c s) (square : Bool) : MulGrants square s := by
  have source := local_base stack
  have read (offset : Nat) (h : offset ≤ 64) (i : Fin 4) :
      s.mem.canRead (s.sp + BitVec.ofNat 64 offset + BitVec.ofNat 64 (i.val * 8)) 8 = true := by
    rw [source, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact caller_region_read _ _ c.stack_valid stack.read _ _ (by
      have := i.isLt
      change 64 + (offset + i.val * 8) + 8 ≤ 256
      omega)
  have write (offset : Nat) (h : offset ≤ 64) (i : Fin 4) :
      s.mem.canWrite (s.sp + BitVec.ofNat 64 offset + BitVec.ofNat 64 (i.val * 8)) 8 = true := by
    rw [source, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact caller_region_write _ _ c.stack_valid stack.write _ _ (by
      have := i.isLt
      change 64 + (offset + i.val * 8) + 8 ≤ 256
      omega)
  have scratchBase : scratch s = (stackArea c.cpu).base := by
    change s.sp - 64#64 = _
    rw [source, BitVec.add_sub_cancel]
  refine ⟨stack.aligned, ?_, ?_, ?_, ?_, ?_⟩
  · cases square
    · exact read 64 (by decide)
    · exact read 32 (by decide)
  · cases square
    · exact read 0 (by decide)
    · exact read 32 (by decide)
  · cases square
    · exact write 32 (by decide)
    · exact write 64 (by decide)
  · intro i
    rw [scratchBase]
    exact caller_region_read _ _ c.stack_valid stack.read _ _ (by
      have := i.isLt
      change i.val * 8 + 8 ≤ 256
      omega)
  · intro i
    rw [scratchBase]
    exact caller_region_write _ _ c.stack_valid stack.write _ _ (by
      have := i.isLt
      change i.val * 8 + 8 ≤ 256
      omega)

theorem RoundStack.copyGrants {base : Word} {c : Call base} {s : State}
    (stack : RoundStack c s) : CopyAccess s :=
  ⟨stack.aligned, fun i => by simpa only [Nat.mul_comm] using (stack.mulGrants false).left i,
    fun i => by simpa only [Nat.mul_comm] using (stack.mulGrants false).result i⟩

end Crypto.Ed25519.FePow.ARM64
