import Proofs.Ed25519FePow.RISCV64Child
import Reference.Ed25519FePow

namespace Crypto.Ed25519.FePow.RISCV64

open Crypto.RISCV64 (CPU Addr Instruction)
open Crypto.Poly1305.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64 (NativeOp)

def exponentProbe (s : CPU) := exponentTest.foldl (fun t op => op.step t) s
def exponentAdvance (s : CPU) := exponentLatch.foldl (fun t op => op.step t) s

def exponentBit (s : CPU) : Bool :=
  let index := s.reg 9#5
  let word := s.mem.read64 (((index >>> 6) <<< 3) + s.reg 18#5)
  (word >>> (index.toNat % 64)).getLsbD 0

structure ExponentProbeView (s out : CPU) : Prop where
  pc : out.pc = s.pc + (if exponentBit s then 24#64 else 36#64)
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
    simp (config := {decide := true}) [exponentProbe, exponentTest, exponentBit, scalarNative, NativeOp.step,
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
    out.pc = s.pc + (if 0 < i.val then -62#64 else 6#64) ∧
      out.reg 9#5 = BitVec.ofNat 64 i.val - 1#64 ∧
      out.mem = s.mem ∧ out.reg 2#5 = s.reg 2#5 := by
  let mid := (s.advance 2).put 9#5 (s.reg 9#5 + (-1#64))
  have shape : exponentAdvance s = (Crypto.AES128CTR.RISCV64.Op.branchNonnegative 9#5 (-64#64)).step mid := rfl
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

private theorem exponent_index : ∀ i : Fin 255,
    ((BitVec.ofNat 64 i.val >>> 6) <<< 3) = BitVec.ofNat 64 (8 * (i.val / 64)) ∧
      (BitVec.ofNat 64 i.val).toNat % 64 = i.val % 64 := by decide +kernel

theorem exponent_value (s : CPU) (i : Fin 255) (e : Nat)
    (index : s.reg 9#5 = BitVec.ofNat 64 i.val)
    (word : s.mem.read64 (s.reg 18#5 + BitVec.ofNat 64 (8 * (i.val / 64))) = exponentWord e (i.val / 64)) :
    exponentBit s = e.testBit i.val := by
  unfold exponentBit
  dsimp only
  rw [index, (exponent_index i).1, BitVec.add_comm (BitVec.ofNat 64 (8 * (i.val / 64))), word,
    (exponent_index i).2, BitVec.getLsbD_ushiftRight, Nat.add_zero]
  exact Crypto.Ed25519.FePow.exponentBit e i.val

theorem selected_path (s : CPU) (i : Fin 255) (e : Nat)
    (index : s.reg 9#5 = BitVec.ofNat 64 i.val)
    (word : s.mem.read64 (s.reg 18#5 + BitVec.ofNat 64 (8 * (i.val / 64))) = exponentWord e (i.val / 64)) :
    (exponentProbe s).pc = s.pc + (if e.testBit i.val then 24#64 else 36#64) ∧
      (exponentProbe s).mem = s.mem := by
  have route := exponentProbe_effect s
  exact ⟨by rw [route.pc, exponent_value s i e index word], route.memory⟩


def productJoin (s : CPU) : CPU := s.advance 18

def copiedSquare (s : CPU) : CPU := execute powerSquareCopy s

end Crypto.Ed25519.FePow.RISCV64
