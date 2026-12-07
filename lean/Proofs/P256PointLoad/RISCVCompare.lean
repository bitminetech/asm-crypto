import Models.P256PointLoadImage
import Proofs.KzgFrFromBytes.Compare
import Proofs.ModularAdd.RISCVEffects
import Proofs.ModularAdd.RISCVReplay
import Proofs.X25519Add.RISCV64Frames

namespace Crypto.P256.PointLoad.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.Poly1305.RISCV64 (Op execute decodeChunk)
open Crypto.X25519.Add.RISCV64 (scalar)
open Crypto.P256.ModAdd (Words subLimbs)
open Crypto.P256.ModAdd.RISCV64 (flagWord single_borrow sub_lo borrow_after_sub)
open Crypto.Kzg.FrFromBytes (borrow_limbs)
open Crypto.Keccak256 (byteLength)

set_option maxRecDepth 16000
set_option maxHeartbeats 8500000

def compareFirst : List Op :=
  [scalar (.load .double 6 27 0) 4, .sltu 5 14 6]

def compareNext (reg : Reg) (off : BitVec 64) : List Op :=
  [scalar (.load .double 6 27 off) 4, .sltu 7 reg 6,
   .core (.core (.sub 28 reg 6)), .sltu 28 28 5, scalar (.or 5 7 28) 4]

def compareModulus : List Op :=
  compareFirst ++ compareNext 15 8 ++ compareNext 16 16 ++ compareNext 17 24

private def decodedSlice (i count : Nat) :=
  ((PointLoadImage.RISCV64.instructions.drop i).take count).mapM decodeChunk

theorem comparison_images : decodedSlice 110 17 = some compareModulus ∧
    decodedSlice 221 17 = some compareModulus := by decide +kernel

def comparisonWords (s : CPU) : Words :=
  ⟨s.reg 14, s.reg 15, s.reg 16, s.reg 17⟩

def modulusWordsAt (s : CPU) : Words :=
  ⟨s.mem.read64 (s.reg 27), s.mem.read64 (s.reg 27 + 8#64),
   s.mem.read64 (s.reg 27 + 16#64), s.mem.read64 (s.reg 27 + 24#64)⟩

structure Comparison (s t : CPU) : Prop where
  borrow : t.reg 5 = flagWord (subLimbs (comparisonWords s) (modulusWordsAt s)).2
  memory : t.mem = s.mem
  words : comparisonWords t = comparisonWords s
  modulus : t.reg 27 = s.reg 27
  stack : t.reg 2 = s.reg 2
  input : t.reg 18 = s.reg 18
  output : t.reg 9 = s.reg 9
  pc : t.pc = s.pc + 68#64

set_option linter.unusedSimpArgs false in
theorem compare_effect (s : CPU) : Comparison s (execute compareModulus s) := by
  constructor <;> simp (config := {decide := true}) [compareModulus, compareFirst, compareNext, execute,
    scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, comparisonWords, modulusWordsAt,
    subLimbs, BitVec.add_assoc, -BitVec.toNat_sub, -BitVec.toNat_ofNat, -BitVec.toNat_or]
  simp only [single_borrow, sub_lo, borrow_after_sub, Bool.not_not]

theorem compare_accept (s : CPU) : (execute compareModulus s).reg 5 ≠ 0#64 ↔
    (comparisonWords s).value < (modulusWordsAt s).value := by
  rw [(compare_effect s).borrow, ← borrow_limbs]
  cases (subLimbs (comparisonWords s) (modulusWordsAt s)).2 <;> decide

end Crypto.P256.PointLoad.RISCV64
