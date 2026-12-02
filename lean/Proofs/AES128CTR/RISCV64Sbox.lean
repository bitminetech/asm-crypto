import Proofs.AES128CTR.RISCV64Code
import Proofs.AES128CTR.Sbox

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Memory Reg)
open Crypto.Keccak256 (byteLength)

private def scalar (op : Crypto.RISCV64.Op) (bytes : Nat) : Op :=
  .core (Crypto.Poly1305.RISCV64.scalar op bytes)

private def xorReg (dst a b : Reg) : Op := scalar (.xor dst a b) 4

def inputReg (i : Fin 8) : Reg := (#v[8#5, 9#5, 18#5, 19#5, 20#5, 21#5, 22#5, 23#5]).get i

def squareInputs (s : CPU) : Planes 64 := fun i =>
  s.reg (inputReg i)

def resultReg (i : Fin 8) : Reg := (#v[5#5, 6#5, 7#5, 28#5, 29#5, 30#5, 31#5, 17#5]).get i

def squareOutputs (s : CPU) : Planes 64 := fun i =>
  s.reg (resultReg i)

def squareCode : List Op :=
  [xorReg 5 8 20, xorReg 5 5 22, xorReg 6 20 22, xorReg 6 6 23, xorReg 7 9 21,
   xorReg 28 20 21, xorReg 28 28 22, xorReg 28 28 23, xorReg 29 18 20, xorReg 29 29 23,
   xorReg 30 21 22, xorReg 31 19 21, xorReg 17 22 23]

def squareStarts : Vector Nat 7 := #v[25, 109, 130, 206, 227, 248, 269]
def squareOffsets : Vector Nat 7 := #v[0x3e, 0x12c, 0x170, 0x24e, 0x292, 0x2d6, 0x31a]

set_option maxRecDepth 4096 in
theorem square_bound (site : Fin 7) :
    let start := squareStarts.get site
    byteLength (sboxInstructions.take start) = squareOffsets.get site ∧
    ((sboxInstructions.drop start).take squareCode.length).mapM decodeChunk = some squareCode := by
  fin_cases site <;> decide +kernel

def runSquare (s : CPU) : CPU := squareCode.foldl (fun cpu op => op.step cpu) s

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem square_effect (s : CPU) :
    let out := runSquare s
    squareOutputs out = square (squareInputs s) ∧ squareInputs out = squareInputs s ∧
      out.mem = s.mem ∧ out.reg 2#5 = s.reg 2#5 ∧ out.reg 10#5 = s.reg 10#5 ∧ out.pc = s.pc + 52#64 := by
  constructor
  · funext i
    fin_cases i <;>
      simp (config := {decide := true}) [runSquare, squareCode, xorReg, scalar, square, squareInputs, squareOutputs,
        inputReg, resultReg, Vector.get,
        Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
        Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step]
  · constructor
    · funext i
      fin_cases i <;>
        simp (config := {decide := true}) [runSquare, squareCode, xorReg, scalar, squareInputs, inputReg, Vector.get,
          Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
          Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step]
    · simp [runSquare, squareCode, xorReg, scalar, Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
        Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
        BitVec.add_assoc]

def affineLaneCode (i : Fin 8) : List Op :=
  [xorReg 11 (resultReg i) (resultReg (i + 4)), xorReg 11 11 (resultReg (i + 5)),
    xorReg 11 11 (resultReg (i + 6)), xorReg 11 11 (resultReg (i + 7))] ++
    (if (0x63#8).getLsbD i.val then [.xorImmediate 11 11 (-1#64)] else []) ++
    [scalar (.store .double 11#5 10#5 (BitVec.ofNat 64 (8 * i.val))) 2]

private def affineLanes : List (Fin 8) := [0, 1, 2, 3, 4, 5, 6, 7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem affine_bound :
    let code := affineLanes.flatMap affineLaneCode
    byteLength (sboxInstructions.take 376) = 0x462 ∧
      ((sboxInstructions.drop 376).take code.length).mapM decodeChunk = some code := by
  decide +kernel

def runAffineLane (s : CPU) (i : Fin 8) : CPU := (affineLaneCode i).foldl (fun cpu op => op.step cpu) s

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem affine_lane_effect (s : CPU) (i : Fin 8) :
    let out := runAffineLane s i
    out.mem = s.mem.write64 (s.reg 10#5 + BitVec.ofNat 64 (8 * i.val)) (affine (squareOutputs s) i) ∧
      out.reg 10#5 = s.reg 10#5 ∧ squareOutputs out = squareOutputs s ∧
      out.pc = s.pc + BitVec.ofNat 64 ((affineLaneCode i).foldl (fun n op => n + op.width) 0) := by
  have invert (w : BitVec 64) : w ^^^ 0xffffffffffffffff#64 = ~~~w := BitVec.xor_allOnes
  refine ⟨?_, ?_, ?_, ?_⟩
  · fin_cases i <;>
      simp (config := {decide := true}) [runAffineLane, affineLaneCode, xorReg, scalar, affine, squareOutputs, resultReg,
        Vector.get, Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
        Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
        Crypto.RISCV64.Width.store, invert]
  · fin_cases i <;>
      simp (config := {decide := true}) [runAffineLane, affineLaneCode, xorReg, scalar, resultReg, Vector.get,
        Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
        Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step]
  · funext lane
    fin_cases i <;> fin_cases lane <;>
      simp (config := {decide := true}) [runAffineLane, affineLaneCode, xorReg, scalar, squareOutputs, resultReg,
        Vector.get, Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
        Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step]
  · fin_cases i <;>
      simp [runAffineLane, affineLaneCode, xorReg, scalar, resultReg, Vector.get, Op.step, Op.width,
        Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.width,
        Crypto.ChaCha20.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.width, Crypto.HMACSHA256.RISCV64.Op.step,
        Crypto.HMACSHA256.RISCV64.Op.width, Crypto.RISCV64.Instruction.step, BitVec.add_assoc]

def writeAffineLanes (mem : Memory) (base : BitVec 64) (data : Planes 64) (lanes : List (Fin 8)) : Memory :=
  lanes.foldl (fun m i => m.write64 (base + BitVec.ofNat 64 (8 * i.val)) (affine data i)) mem

theorem affine_fold_effect (s : CPU) (lanes : List (Fin 8)) :
    let out := lanes.foldl runAffineLane s
    out.mem = writeAffineLanes s.mem (s.reg 10#5) (squareOutputs s) lanes ∧
      out.reg 10#5 = s.reg 10#5 ∧ squareOutputs out = squareOutputs s := by
  induction lanes generalizing s with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons i lanes ih =>
    obtain ⟨mem, ptr, values, _⟩ := affine_lane_effect s i
    obtain ⟨afterMem, afterPtr, afterValues⟩ := ih (runAffineLane s i)
    refine ⟨?_, afterPtr.trans ptr, afterValues.trans values⟩
    unfold writeAffineLanes at afterMem ⊢
    rw [List.foldl_cons, afterMem, mem, ptr, values]
    rfl

theorem affine_effect (s : CPU) :
    let out := affineLanes.foldl runAffineLane s
    out.mem = writeAffineLanes s.mem (s.reg 10#5) (squareOutputs s) affineLanes ∧
      out.reg 10#5 = s.reg 10#5 ∧ squareOutputs out = squareOutputs s := affine_fold_effect s affineLanes

private def move (dst src : Reg) : Op := scalar (.add dst 0#5 src) 2

def multiplyBody : List Op :=
  [move 15 17, move 17 31, move 31 30, move 30 29, xorReg 29 28 15,
   xorReg 28 7 15, move 7 6, xorReg 6 5 15, move 5 15,
   scalar (.add 11#5 14#5 13#5) 4, scalar (.load .double 11#5 11#5 0#64) 2] ++
    affineLanes.flatMap (fun i => [scalar (.and 12#5 (inputReg i) 11#5) 4,
      xorReg (resultReg i) (resultReg i) 12]) ++ [scalar (.addi 13#5 13#5 (-8#64)) 2]

def multiplyBranch : Op := .branchNonnegative 13#5 (-96#64)

private def multiplyStarts : Vector Nat 4 := #v[64, 169, 300, 347]
def multiplyOffsets : Vector Nat 4 := #v[0xa8, 0x1da, 0x374, 0x3fe]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem multiply_bound (site : Fin 4) :
    let start := multiplyStarts.get site
    byteLength (sboxInstructions.take start) = multiplyOffsets.get site ∧
    ((sboxInstructions.drop start).take (multiplyBody.length + 1)).mapM decodeChunk =
      some (multiplyBody ++ [multiplyBranch]) := by
  fin_cases site <;> decide +kernel

def runMultiplyBody (s : CPU) : CPU := multiplyBody.foldl (fun cpu op => op.step cpu) s

def coefficientAddress (s : CPU) : BitVec 64 := s.reg 14#5 + s.reg 13#5

theorem multiply_coefficient_pointer (s : CPU) :
    ((multiplyBody.take 10).foldl (fun cpu op => op.step cpu) s).reg 11#5 = coefficientAddress s := by
  simp (config := {decide := true}) [multiplyBody, move, scalar, xorReg, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, coefficientAddress]

theorem multiply_coefficient_memory (s : CPU) :
    ((multiplyBody.take 10).foldl (fun cpu op => op.step cpu) s).mem = s.mem := by
  simp [multiplyBody, move, scalar, xorReg, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
theorem multiply_body_effect (s : CPU) :
    let out := runMultiplyBody s
    squareOutputs out = multiplyStep (squareInputs s) (s.mem.read64 (coefficientAddress s)) (squareOutputs s) ∧
      squareInputs out = squareInputs s ∧ out.mem = s.mem ∧
      out.reg 13#5 = s.reg 13#5 - 8#64 ∧ out.reg 14#5 = s.reg 14#5 ∧
      out.reg 2#5 = s.reg 2#5 ∧ out.reg 10#5 = s.reg 10#5 ∧ out.pc = s.pc + 96#64 := by
  have zero : s.reg 0#5 = 0#64 := rfl
  refine ⟨?_, ?_, ?_⟩
  · funext i
    fin_cases i <;>
      simp (config := {decide := true}) [runMultiplyBody, multiplyBody, move, scalar, affineLanes, xorReg,
        squareOutputs, squareInputs, inputReg, resultReg, coefficientAddress, multiplyStep, timesX, Vector.get,
        Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
        Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, zero]
  · funext i
    fin_cases i <;>
      simp (config := {decide := true}) [runMultiplyBody, multiplyBody, move, scalar, affineLanes, xorReg,
        squareInputs, inputReg, resultReg, Vector.get, Op.step, Crypto.Poly1305.RISCV64.scalar,
        Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
        Crypto.RISCV64.Instruction.step]
  · simp (config := {decide := true}) [runMultiplyBody, multiplyBody, move, scalar, affineLanes, xorReg,
      inputReg, resultReg, Vector.get, Op.step, Crypto.Poly1305.RISCV64.scalar,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, BitVec.add_assoc, BitVec.sub_eq_add_neg]

set_option maxRecDepth 4096 in
theorem multiply_branch_effect (s : CPU) (i : Fin 8)
    (offset : s.reg 13#5 = BitVec.ofNat 64 (8 * i.val) - 8#64) :
    let out := multiplyBranch.step s
    out.pc = (if i = 0 then s.pc + 4#64 else s.pc - 96#64) ∧ out.regs = s.regs ∧ out.mem = s.mem := by
  have sign : ∀ j : Fin 8, (0 ≤ ((BitVec.ofNat 64 (8 * j.val) - 8#64).toInt)) ↔ j ≠ 0 := by
    decide +kernel
  simp only [multiplyBranch, Op.step, offset, sign i]
  by_cases last : i = 0 <;> simp [last, Crypto.RISCV64.CPU.advance, BitVec.sub_eq_add_neg]

def runMultiplyStep (s : CPU) : CPU := multiplyBranch.step (runMultiplyBody s)

set_option maxRecDepth 4096 in
theorem multiply_step_effect (s : CPU) (i : Fin 8) (offset : s.reg 13#5 = BitVec.ofNat 64 (8 * i.val)) :
    let out := runMultiplyStep s
    squareOutputs out = multiplyStep (squareInputs s) (s.mem.read64 (coefficientAddress s)) (squareOutputs s) ∧
      squareInputs out = squareInputs s ∧ out.mem = s.mem ∧
      out.reg 13#5 = s.reg 13#5 - 8#64 ∧ out.reg 14#5 = s.reg 14#5 ∧
      out.reg 2#5 = s.reg 2#5 ∧ out.reg 10#5 = s.reg 10#5 ∧
      out.pc = (if i = 0 then s.pc + 100#64 else s.pc) := by
  let body := runMultiplyBody s
  obtain ⟨value, inputs, mem, index, coefficientBase, stack, output, pc⟩ := multiply_body_effect s
  have next : body.reg 13#5 = BitVec.ofNat 64 (8 * i.val) - 8#64 := by
    rw [index, offset]
  obtain ⟨branch, regs, afterMem⟩ := multiply_branch_effect body i next
  have unchanged (r : Reg) : (runMultiplyStep s).reg r = body.reg r := by
    unfold Crypto.RISCV64.CPU.reg runMultiplyStep
    rw [regs]
  refine ⟨?_, ?_, afterMem.trans mem, (unchanged 13).trans index, (unchanged 14).trans coefficientBase,
    (unchanged 2).trans stack, (unchanged 10).trans output, ?_⟩
  · have kept : squareOutputs (runMultiplyStep s) = squareOutputs body := funext fun j => unchanged (resultReg j)
    exact kept.trans value
  · have kept : squareInputs (runMultiplyStep s) = squareInputs body := funext fun j => unchanged (inputReg j)
    exact kept.trans inputs
  · change (multiplyBranch.step body).pc = _
    rw [branch, pc]
    by_cases last : i = 0 <;> simp [last, BitVec.sub_eq_add_neg, BitVec.add_assoc]

private def descending : Nat → List Nat
  | 0 => []
  | n + 1 => n :: descending n

def runMultiplication (s : CPU) (count : Nat) : CPU :=
  (descending count).foldl (fun state _ => runMultiplyStep state) s

theorem run_multiplication_succ (s : CPU) (count : Nat) :
    runMultiplication s (count + 1) = runMultiplication (runMultiplyStep s) count := by
  simp only [runMultiplication, descending, List.foldl_cons]

private def coefficientSlot (s : CPU) (i : Nat) : BitVec 64 := s.reg 14#5 + BitVec.ofNat 64 (8 * i)

attribute [local irreducible] runMultiplyStep

set_option maxRecDepth 4096 in
theorem multiplication_loop_effect (s : CPU) (count : Nat) (bound : count ≤ 8)
    (offset : 0 < count → s.reg 13#5 = BitVec.ofNat 64 (8 * (count - 1))) :
    let out := runMultiplication s count
    squareOutputs out = (descending count).foldl
      (fun plans i => multiplyStep (squareInputs s) (s.mem.read64 (coefficientSlot s i)) plans) (squareOutputs s) ∧
      squareInputs out = squareInputs s ∧ out.mem = s.mem ∧ out.reg 14#5 = s.reg 14#5 ∧
      out.reg 2#5 = s.reg 2#5 ∧ out.reg 10#5 = s.reg 10#5 ∧
      out.pc = (if count = 0 then s.pc else s.pc + 100#64) := by
  induction count generalizing s with
  | zero => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    let i : Fin 8 := ⟨n, by omega⟩
    let next := runMultiplyStep s
    have start : s.reg 13#5 = BitVec.ofNat 64 (8 * i.val) := offset (Nat.zero_lt_succ n)
    obtain ⟨result, input, mem, index, base, stack, output, pc⟩ := multiply_step_effect s i start
    have decrement : ∀ k : Fin 8, k.val ≠ 0 →
        BitVec.ofNat 64 (8 * k.val) - 8#64 = BitVec.ofNat 64 (8 * (k.val - 1)) := by
      decide +kernel
    have offset' (positive : 0 < n) : next.reg 13#5 = BitVec.ofNat 64 (8 * (n - 1)) := by
      rw [index, start]
      exact decrement i (Nat.ne_of_gt positive)
    obtain ⟨after, afterInput, afterMem, afterBase, afterSP, afterPtr, afterPC⟩ := ih next (by omega) offset'
    have coeff (j : Nat) : coefficientSlot next j = coefficientSlot s j := by
      change next.reg 14#5 = s.reg 14#5 at base
      rw [coefficientSlot, coefficientSlot, base]
    have here : coefficientAddress s = coefficientSlot s n := by
      rw [coefficientAddress, coefficientSlot, start]
    simp only [runMultiplication, descending, List.foldl_cons]
    refine ⟨?_, afterInput.trans input, afterMem.trans mem, afterBase.trans base,
      afterSP.trans stack, afterPtr.trans output, ?_⟩
    · change squareOutputs (runMultiplication next n) = _
      rw [after, input, mem, result, here]
      simp only [coeff]
    · change (runMultiplication next n).pc = _
      rw [afterPC, pc]
      by_cases zero : n = 0
      · subst n
        rfl
      · have nonzero : i ≠ 0 := fun equal => zero (congrArg Fin.val equal)
        simp [zero, nonzero]

theorem multiplication_effect (s : CPU) (offset : s.reg 13#5 = 56#64)
    (initial : squareOutputs s = fun _ => 0) :
    let out := runMultiplication s 8
    squareOutputs out = multiply (squareInputs s) (fun i => s.mem.read64 (coefficientSlot s i.val)) ∧
      squareInputs out = squareInputs s ∧ out.mem = s.mem ∧ out.reg 14#5 = s.reg 14#5 ∧
      out.reg 2#5 = s.reg 2#5 ∧ out.reg 10#5 = s.reg 10#5 ∧
      out.pc = s.pc + 100#64 := by
  obtain ⟨result, rest⟩ := multiplication_loop_effect s 8 (by decide) (fun _ => offset)
  refine ⟨?_, rest⟩
  rw [result, initial]
  rfl

end Crypto.AES128CTR.RISCV64
