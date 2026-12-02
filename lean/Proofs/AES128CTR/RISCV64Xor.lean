import Proofs.AES128CTR.RISCV64Code
import Proofs.ChaCha20.ARM64XorChunk

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Width)
open Crypto.ChaCha20.ARM64 (CopyWidth)
open Crypto.Keccak256 (byteLength decodeSequence)

private def scalar (op : Crypto.RISCV64.Op) (width : Nat) : Op :=
  .core (Crypto.Poly1305.RISCV64.scalar op width)

private def width : CopyWidth → Width
  | .word => .double
  | .byte => .byte

def copySource (s : CPU) := s.reg 18#5
def copyStream (s : CPU) := s.reg 7#5
def copyTarget (s : CPU) := s.reg 19#5

def copyInstructions (w : CopyWidth) : List Op :=
  let count := BitVec.ofNat 64 w.bytes
  [scalar (.load (width w) 28 18 0) 4, scalar (.load (width w) 29 7 0) 4,
   scalar (.xor 28 28 29) 4, scalar (.store (width w) 28 19 0) 4,
   scalar (.addi 18 18 count) 2, scalar (.addi 7 7 count) 2, scalar (.addi 19 19 count) 2,
   scalar (.addi 6 6 (-count)) 2]

private def decoded :=
  decodeSequence decodeChunk Op.width (byteLength ctrXorInstructions) 0 ctrXorInstructions

private def fragment (start stop : Nat) (code : List Op) : Prop :=
  (decoded.map fun entries => (entries.filter fun p => start ≤ p.1 && p.1 < stop).map Prod.snd) = some code

set_option maxRecDepth 8192 in
theorem copy_bound :
    fragment 0x190 0x1a8 (copyInstructions .word) ∧ fragment 0x1ae 0x1c6 (copyInstructions .byte) := by
  unfold fragment
  decide +kernel

def runCopy (w : CopyWidth) (s : CPU) : CPU :=
  (copyInstructions w).foldl (fun cpu op => op.step cpu) s

def copyMemory (w : CopyWidth) (s : CPU) : Crypto.RISCV64.Memory :=
  (width w).store s.mem (copyTarget s)
    ((width w).load s.mem (copySource s) ^^^ (width w).load s.mem (copyStream s))

set_option maxRecDepth 4096 in
theorem copy_effect (w : CopyWidth) (s : CPU) :
    let out := runCopy w s
    let count := BitVec.ofNat 64 w.bytes
    out.mem = copyMemory w s ∧ out.pc = s.pc + 24#64 ∧
      copySource out = copySource s + count ∧ copyTarget out = copyTarget s + count ∧
      copyStream out = copyStream s + count ∧ out.reg 6#5 = s.reg 6#5 - count ∧ out.reg 20#5 = s.reg 20#5 ∧
      out.reg 2#5 = s.reg 2#5 ∧ out.reg 9#5 = s.reg 9#5 ∧ out.reg 21#5 = s.reg 21#5 ∧
      out.reg 22#5 = s.reg 22#5 ∧ out.reg 23#5 = s.reg 23#5 := by
  cases w <;> simp (config := {decide := true}) [runCopy, copyInstructions, copyMemory, copySource, copyStream,
    copyTarget, CopyWidth.bytes, CopyWidth.memoryWidth, Arm64.MemWidth.bytes, scalar, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, BitVec.sub_eq_add_neg, BitVec.add_assoc]

def copyGuard : CopyWidth → List Op
  | .word => [scalar (.addi 5 0 8) 2, scalar (.branch .ltu 6 5 30) 4]
  | .byte => [scalar (.branch .eq 6 0 (-240#64)) 4]

def copyRepeat : CopyWidth → Op
  | .word => scalar (.jump (-30#64)) 2
  | .byte => scalar (.jump (-28#64)) 2

set_option maxRecDepth 8192 in
theorem copy_control_bound :
    fragment 0x18a 0x1aa (copyGuard .word ++ copyInstructions .word ++ [copyRepeat .word]) ∧
    fragment 0x1aa 0x1c8 (copyGuard .byte ++ copyInstructions .byte ++ [copyRepeat .byte]) := by
  unfold fragment
  decide +kernel

def runCopyGuard (w : CopyWidth) (s : CPU) : CPU :=
  (copyGuard w).foldl (fun cpu op => op.step cpu) s

set_option maxRecDepth 4096 in
theorem copy_guard_effect (w : CopyWidth) (s : CPU) :
    let out := runCopyGuard w s
    out.pc = s.pc + (if (s.reg 6#5).toNat < w.bytes then
      (match w with | .word => 32#64 | .byte => -240#64)
      else (match w with | .word => 6#64 | .byte => 4#64)) ∧
    out.mem = s.mem ∧ (∀ r, r ≠ 5#5 → out.reg r = s.reg r) := by
  cases w with
  | word =>
    have zero : s.reg 0#5 = 0#64 := rfl
    by_cases short : (s.reg 6#5).toNat < 8
    · simp (config := {decide := true}) [runCopyGuard, copyGuard, scalar, Op.step, Crypto.Poly1305.RISCV64.scalar,
        Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
        Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Branch.taken, BitVec.ult, BitVec.add_assoc, zero, short,
        CopyWidth.bytes, CopyWidth.memoryWidth, Arm64.MemWidth.bytes]
      intro r unchanged
      change ((s.advance 2).put 5#5 8#64).reg r = s.reg r
      by_cases zeroReg : r = 0#5
      · subst r; rfl
      · have nonzero : r ≠ (0 : Crypto.RISCV64.Reg) := zeroReg
        simp only [Crypto.RISCV64.reg_put, nonzero, unchanged, if_false, Crypto.RISCV64.reg_advance]
    · simp (config := {decide := true}) [runCopyGuard, copyGuard, scalar, Op.step, Crypto.Poly1305.RISCV64.scalar,
        Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
        Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Branch.taken, BitVec.ult, BitVec.add_assoc, zero, short,
        CopyWidth.bytes, CopyWidth.memoryWidth, Arm64.MemWidth.bytes]
      intro r unchanged
      by_cases zeroReg : r = 0#5
      · subst r; rfl
      · simp only [zeroReg, unchanged, if_false]
  | byte =>
    have zero : s.reg 0#5 = 0#64 := rfl
    have exhausted : (s.reg 6#5).toNat < 1 ↔ s.reg 6#5 = 0#64 := by
      rw [Nat.lt_one_iff, BitVec.toNat_eq]
      rfl
    by_cases empty : s.reg 6#5 = 0#64 <;>
      simp [runCopyGuard, copyGuard, scalar, Op.step, Crypto.Poly1305.RISCV64.scalar,
        Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
        Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Branch.taken, zero, exhausted, empty,
        CopyWidth.bytes, CopyWidth.memoryWidth, Arm64.MemWidth.bytes, Crypto.RISCV64.CPU.advance]
    all_goals simp only [Crypto.RISCV64.CPU.reg, implies_true]

end Crypto.AES128CTR.RISCV64
