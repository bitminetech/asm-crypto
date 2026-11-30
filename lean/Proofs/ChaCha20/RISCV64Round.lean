import Proofs.ChaCha20.KernelBV
import Proofs.ChaCha20.RISCV64Code
import Proofs.ChaCha20.Round
import Std.Tactic.BVDecide

namespace Crypto.ChaCha20.RISCV64

open Crypto.RISCV64 (Addr Reg CPU Instruction)
open EthLib.Base (rotl32)
open EthLib.Cryptography.ChaCha20Poly1305 (State doubleRound)

def slotReg (i : Slot) : Reg :=
  BitVec.ofNat 5 (if i.val < 2 then 8 + i.val else if i.val < 12 then 16 + i.val else 2 + i.val)

def readWords (cpu : CPU) : State :=
  Vector.ofFn fun i => UInt32.ofBitVec ((cpu.reg (slotReg i)).setWidth 32)

private theorem slotProperties :
    (∀ i : Slot, slotReg i ≠ 0 ∧ slotReg i ≠ 5 ∧ slotReg i ≠ 6) ∧
    (∀ i j : Slot, slotReg i = slotReg j → i = j) := by decide +kernel

private def rotationShift : Rotation → BitVec 5 × BitVec 5
  | .by16 => (16, 16)
  | .by12 => (12, 20)
  | .by8 => (8, 24)
  | .by7 => (7, 25)

def rvInstructions : WordInstruction → List Instruction
  | .add d s => [⟨.addw (slotReg d) (slotReg d) (slotReg s), 4⟩]
  | .xor d s =>
    let regD := slotReg d
    let regS := slotReg s
    let width := if 8 ≤ regD.toNat ∧ regD.toNat < 16 ∧ 8 ≤ regS.toNat ∧ regS.toNat < 16 then 2 else 4
    [⟨.xor regD regD regS, width⟩]
  | .rotate d amount =>
    let regD := slotReg d
    let (left, right) := rotationShift amount
    [⟨.slliw 5 regD left, 4⟩, ⟨.srliw regD regD right, 4⟩, ⟨.or regD regD 5, 4⟩]

def roundStart : Nat := 0x68

def loopControl : Nat := 0x2dc

def roundCode : Option (List Op) := do
  let code ← blockCode
  return (code.filter fun (offset, _) => roundStart ≤ offset && offset < loopControl).map Prod.snd

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem round_decoded :
    roundCode = some ((doubleCode.flatMap rvInstructions).map (fun i => .core (.scalar i))) := by
  decide +kernel

private theorem readWords_put (cpu : CPU) (d : Slot) (v : Addr) (n : Nat) :
    readWords ((cpu.advance n).put (slotReg d) v) =
      (readWords cpu).set d (UInt32.ofBitVec (v.setWidth 32)) := by
  apply Vector.ext
  intro i hi
  let j : Slot := ⟨i, hi⟩
  have h : slotReg j = slotReg d ↔ d.val = i := by
    constructor
    · intro eq
      exact congrArg Fin.val (slotProperties.2 j d eq).symm
    · intro eq
      exact congrArg slotReg (Fin.ext eq.symm)
  simp only [readWords, Vector.getElem_ofFn, Vector.getElem_set, Crypto.RISCV64.reg_put,
    Crypto.RISCV64.reg_advance]
  change UInt32.ofBitVec
    ((if slotReg j = 0 then 0 else if slotReg j = slotReg d then v else cpu.reg (slotReg j)).setWidth 32) =
      if d.val = i then UInt32.ofBitVec (v.setWidth 32)
      else UInt32.ofBitVec ((cpu.reg (slotReg j)).setWidth 32)
  simp only [slotProperties.1 j |>.1, if_false, h]
  split <;> rfl

@[simp] private theorem readWords_temp (cpu : CPU) (v : Addr) (n : Nat) :
    readWords ((cpu.advance n).put 5 v) = readWords cpu := by
  apply Vector.ext
  intro i hi
  simp only [readWords, Vector.getElem_ofFn, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]
  simp only [(slotProperties.1 ⟨i, hi⟩).1, (slotProperties.1 ⟨i, hi⟩).2.1, if_false]

private theorem lowSign (w : BitVec 32) : (w.signExtend 64).setWidth 32 = w := by bv_kernel

set_option maxHeartbeats 1500000 in
private theorem rotate_lanes (w : BitVec 32) (count : Rotation) :
    UInt32.ofBitVec (((w >>> (rotationShift count).2.toNat).signExtend 64 |||
       (w <<< (rotationShift count).1.toNat).signExtend 64).setWidth 32) =
      rotl32 (UInt32.ofBitVec w) count.left := by
  apply UInt32.toBitVec_inj.mp
  cases count <;>
    simp only [rotationShift, Rotation.left, rotl32, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft,
      UInt32.toBitVec_shiftRight] <;> bv_kernel

private theorem readWords_get (cpu : CPU) (i : Slot) :
    (readWords cpu)[i] = UInt32.ofBitVec ((cpu.reg (slotReg i)).setWidth 32) := by
  change (Vector.ofFn fun j => UInt32.ofBitVec ((cpu.reg (slotReg j)).setWidth 32))[i.val] = _
  rw [Vector.getElem_ofFn]

attribute [local irreducible] readWords slotReg
set_option maxHeartbeats 2000000 in
private theorem execute_word (cpu : CPU) (op : WordInstruction) :
    readWords (Crypto.RISCV64.run (rvInstructions op) cpu) = WordInstruction.step (readWords cpu) op := by
  cases op with
  | add d s =>
    simp only [rvInstructions, Crypto.RISCV64.run, List.foldl_cons, List.foldl_nil, Instruction.step]
    rw [readWords_put, lowSign]
    simp only [WordInstruction.step, readWords_get]
    apply congrArg (fun word : UInt32 => (readWords cpu).set d word)
    apply UInt32.toBitVec_inj.mp
    simp only [UInt32.toBitVec_ofBitVec, UInt32.toBitVec_add]
  | xor d s =>
    simp only [rvInstructions, Crypto.RISCV64.run, List.foldl_cons, List.foldl_nil, Instruction.step]
    rw [readWords_put, BitVec.setWidth_xor]
    simp only [WordInstruction.step, readWords_get]
    apply congrArg (fun word : UInt32 => (readWords cpu).set d word)
    apply UInt32.toBitVec_inj.mp
    simp only [UInt32.toBitVec_ofBitVec, UInt32.toBitVec_xor]
  | rotate d amount =>
    let temp := (cpu.advance 4).put 5
      (((cpu.reg (slotReg d)).setWidth 32 <<< (rotationShift amount).1.toNat).signExtend 64)
    let mid := (temp.advance 4).put (slotReg d)
      (((temp.reg (slotReg d)).setWidth 32 >>> (rotationShift amount).2.toNat).signExtend 64)
    have hd := (slotProperties.1 d).1
    have hd5 := (slotProperties.1 d).2.1
    change readWords ((mid.advance 4).put (slotReg d) (mid.reg (slotReg d) ||| mid.reg 5)) = _
    rw [readWords_put, readWords_put, readWords_temp]
    simp only [mid, temp, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, hd, hd5, if_false,
      if_true, Ne.symm hd5, show (5 : Reg) ≠ 0 by decide, rotate_lanes, lowSign,
      WordInstruction.step, readWords_get]
    rw [Vector.set_set]

theorem execute_round_operations (ops : List WordInstruction) (cpu : CPU) :
    readWords (Crypto.RISCV64.run (ops.flatMap rvInstructions) cpu) =
      ops.foldl WordInstruction.step (readWords cpu) := by
  induction ops generalizing cpu with
  | nil => rfl
  | cons op ops ih =>
    simp only [List.flatMap_cons, Crypto.RISCV64.run, List.foldl_append, List.foldl_cons]
    rw [← Crypto.RISCV64.run, ← Crypto.RISCV64.run, ih, execute_word]

theorem round_computes (cpu : CPU) :
    readWords (Crypto.RISCV64.run (doubleCode.flatMap rvInstructions) cpu) =
      doubleRound (readWords cpu) := by
  rw [execute_round_operations, double_code]

end Crypto.ChaCha20.RISCV64
