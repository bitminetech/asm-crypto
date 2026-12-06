import Proofs.Ed25519PublicKey.RISCV64NativeCode
import Proofs.Ed25519PublicKey.RISCV64PointSnapshot

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Instruction)
open Crypto.Poly1305.RISCV64

private def op (scalarOp : Crypto.RISCV64.Op) (width : Nat) : NativeOp :=
  .core (.core (.core (scalar scalarOp width)))

def squareCall : List Op :=
  [scalar (.addi 10 2 32#64) 2, scalar (.addi 11 2 32#64) 2, scalar (.addi 12 2 32#64) 2,
    .core (.core (.jal 1#5 292#64))]

def productCall : List Op :=
  [scalar (.addi 10 2 32#64) 2, scalar (.addi 11 2 32#64) 2, scalar (.add 12 0 2) 2,
    .core (.core (.jal 1#5 258#64))]

def exponentTest : List NativeOp :=
  [op (.srli 5 9 6#6) 4, op (.slli 5 5 3#6) 2, op (.add 5 5 18) 2,
    op (.load .double 5 5 0#64) 4, .core (.shiftRight 5#5 5#5 9#5), op (.andi 5 5 1#64) 4,
    op (.branch .eq 5 0 14#64) 4]

def exponentLatch : List NativeOp :=
  [op (.addi 9 9 (-1#64)) 2, .core (.core (.branchNonnegative 9#5 (-46#64)))]

def exponentProbe (s : CPU) := exponentTest.foldl (fun t op => op.step t) s
def exponentAdvance (s : CPU) := exponentLatch.foldl (fun t op => op.step t) s

def powerInstructions := Ed25519PublicKeyImage.RISCV64.fe_pow

private def code := powerInstructions

def powerSquareCallImage := (code.drop 30).take 4
def powerProductCallImage := (code.drop 41).take 4
def powerProbeLoadImage := (code.drop 34).take 4
def powerProbeTailImage := (code.drop 39).take 2
def powerDecrementImage := (code.drop 45).take 1
def powerShiftImage := code[38]!

def powerProbeLoadCode : List Op :=
  [scalar (.srli 5 9 6#6) 4, scalar (.slli 5 5 3#6) 2, scalar (.add 5 5 18) 2,
    scalar (.load .double 5 5 0#64) 4]
def powerProbeTailCode : List Op :=
  [scalar (.andi 5 5 1#64) 4, scalar (.branch .eq 5 0 14#64) 4]
def powerDecrementCode : List Op := [scalar (.addi 9 9 (-1#64)) 2]


theorem powerControl_decodes :
    ((code.drop 30).take 4).mapM decodeChunk = some squareCall ∧
      ((code.drop 41).take 4).mapM decodeChunk = some productCall ∧
      ((code.drop 34).take 7).mapM decodeNative = some exponentTest ∧
      ((code.drop 45).take 2).mapM decodeNative = some exponentLatch := by decide +kernel

def exponentBit (s : CPU) : Bool :=
  let index := s.reg 9#5
  let word := s.mem.read64 (((index >>> 6) <<< 3) + s.reg 18#5)
  (word >>> (index.toNat % 64)).getLsbD 0

structure ExponentProbeView (s out : CPU) : Prop where
  pc : out.pc = s.pc + (if exponentBit s then 24#64 else 34#64)
  stack : out.reg 2#5 = s.reg 2#5
  counter : out.reg 9#5 = s.reg 9#5
  exponent : out.reg 18#5 = s.reg 18#5
  target : out.reg 8#5 = s.reg 8#5
  memory : out.mem = s.mem

private theorem lowBit (x : Addr) : (x &&& 1#64 = 0#64) ↔ x.getLsbD 0 = false := by
  rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD]
  cases x.getLsbD 0 <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem exponentProbe_effect (s : CPU) : ExponentProbeView s (exponentProbe s) := by
  have bound (i : Addr) : (i.setWidth 6).toNat = i.toNat % 64 := rfl
  constructor <;>
    simp (config := {decide := true}) [exponentProbe, exponentTest, exponentBit, op, NativeOp.step,
      Crypto.X25519.Invert.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.step,
      Op.step, scalar, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Instruction.step, Crypto.RISCV64.Branch.taken, Crypto.RISCV64.Width.load,
      BitVec.add_assoc, CPU.reg, CPU.advance, CPU.put, bound, lowBit]
  all_goals split <;> simp_all

private theorem noNegative : ∀ i : Fin 255,
    (0 ≤ (BitVec.ofNat 64 i.val + (-1#64)).toInt) ↔ 0 < i.val := by decide +kernel

private theorem pcKeeps (s : CPU) (pc : Addr) (r : Crypto.RISCV64.Reg) :
    ({s with pc} : CPU).reg r = s.reg r := rfl

set_option maxRecDepth 8192 in
theorem exponentAdvance_effect (s : CPU) (i : Fin 255) (input : s.reg 9#5 = BitVec.ofNat 64 i.val) :
    let out := exponentAdvance s
    out.pc = s.pc + (if 0 < i.val then -44#64 else 6#64) ∧
      out.reg 9#5 = BitVec.ofNat 64 i.val - 1#64 ∧
      out.mem = s.mem ∧ out.reg 2#5 = s.reg 2#5 := by
  let mid := (s.advance 2).put 9#5 (s.reg 9#5 + (-1#64))
  have shape : exponentAdvance s = (Crypto.AES128CTR.RISCV64.Op.branchNonnegative 9#5 (-46#64)).step mid := rfl
  have index : mid.reg 9#5 = BitVec.ofNat 64 i.val + (-1#64) := by simp [mid, input]
  dsimp only
  rw [shape]
  simp only [Crypto.AES128CTR.RISCV64.Op.step, index]
  by_cases next : 0 < i.val
  · rw [if_pos ((noNegative i).mpr next)]
    exact ⟨by simp [mid, next, BitVec.add_assoc],
      (pcKeeps mid _ _).trans (index.trans (BitVec.sub_eq_add_neg _ _).symm), rfl,
      (pcKeeps mid _ _).trans (by simp [mid])⟩
  · rw [if_neg (fun more => next ((noNegative i).mp more))]
    exact ⟨by simp [mid, next, BitVec.add_assoc],
      index.trans (BitVec.sub_eq_add_neg _ _).symm, rfl, by simp [mid]⟩

end Crypto.Ed25519.PublicKey.RISCV64
