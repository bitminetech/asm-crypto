import Proofs.AES128CTR.RISCV64Transpose

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Reg)

private def scalar (op : Crypto.RISCV64.Op) (width : Nat) : Op :=
  .core (Crypto.Poly1305.RISCV64.scalar op width)

def byteSwapAt (i : Fin 12) : WordSwap := byteSwaps[i.val]'i.isLt
def byteMaskRegister (i : Fin 12) : Reg := BitVec.ofNat 5 (14 + i.val / 4)
def byteMaskOpBytes (i : Fin 12) : Nat := if i.val < 8 then 2 else 4

def byteSwapCode (i : Fin 12) : List Op :=
  let swap := byteSwapAt i
  let a := transposeRegister swap.left
  let b := transposeRegister swap.right
  let n := BitVec.ofNat 6 swap.distance
  [scalar (.srli 9 a n) 4, scalar (.xor 9 9 b) 4, scalar (.and 9 9 (byteMaskRegister i)) (byteMaskOpBytes i),
    scalar (.xor b b 9) 4, scalar (.slli 9 9 n) 2, scalar (.xor a a 9) 4]

set_option maxRecDepth 8192 in
theorem byte_swap_bound (i : Fin 12) :
    ((bitsliceInstructions.drop (38 + 6 * i.val)).take 6).mapM decodeChunk = some (byteSwapCode i) ∧
      ((bitsliceInstructions.drop (255 + 6 * i.val)).take 6).mapM decodeChunk = some (byteSwapCode i) := by
  fin_cases i <;> decide +kernel

def transposeWords (s : CPU) : Words := fun i => s.reg (transposeRegister i)

set_option maxRecDepth 8192 in
theorem byte_swap_effect (s : CPU) (i : Fin 12) (mask : s.reg (byteMaskRegister i) = (byteSwapAt i).mask) :
    let out := runDecoded (byteSwapCode i) s
    transposeWords out = (byteSwapAt i).transform (transposeWords s) ∧
      (∀ r : Reg, r ≠ 9#5 → (∀ j : Fin 8, r ≠ transposeRegister j) → out.reg r = s.reg r) ∧
      out.mem = s.mem ∧ out.pc = s.pc + BitVec.ofNat 64 (18 + byteMaskOpBytes i) := by
  let swap := byteSwapAt i
  let left := transposeRegister swap.left
  let right := transposeRegister swap.right
  let maskReg := byteMaskRegister i
  have general : ∀ j : Fin 8, transposeRegister j ≠ 0#5 ∧ transposeRegister j ≠ 9#5 := by decide +kernel
  have pair (j : Fin 12) : transposeRegister (byteSwapAt j).left ≠ transposeRegister (byteSwapAt j).right := by
    fin_cases j <;> decide +kernel
  have stays (j : Fin 12) : byteMaskRegister j ≠ 0#5 ∧ byteMaskRegister j ≠ 9#5 := by
    fin_cases j <;> decide +kernel
  have near (j : Fin 12) : (byteSwapAt j).distance < 64 := by fin_cases j <;> decide +kernel
  have injective : ∀ a b : Fin 8, transposeRegister a = transposeRegister b → a = b := by decide +kernel
  obtain ⟨maskZero, maskTemp⟩ := stays i
  obtain ⟨leftZero, leftTemp⟩ := general swap.left
  obtain ⟨rightZero, rightTemp⟩ := general swap.right
  have other : left ≠ right := pair i
  have lhs (j : Fin 8) (h : j ≠ swap.left) : transposeRegister j ≠ left := fun same => h (injective _ _ same)
  have rhs (j : Fin 8) (h : j ≠ swap.right) : transposeRegister j ≠ right := fun same => h (injective _ _ same)
  let out := runDecoded (byteSwapCode i) s
  have program : out = runDecoded
      [scalar (.srli 9 left (BitVec.ofNat 6 swap.distance)) 4, scalar (.xor 9 9 right) 4,
       scalar (.and 9 9 maskReg) (byteMaskOpBytes i), scalar (.xor right right 9) 4,
       scalar (.slli 9 9 (BitVec.ofNat 6 swap.distance)) 2, scalar (.xor left left 9) 4] s := rfl
  have maskValue : s.reg maskReg = swap.mask := mask
  have distance : swap.distance % 64 = swap.distance := Nat.mod_eq_of_lt (near i)
  change transposeWords out = swap.transform (transposeWords s) ∧
    (∀ r : Reg, r ≠ 9#5 → (∀ j : Fin 8, r ≠ transposeRegister j) → out.reg r = s.reg r) ∧
    out.mem = s.mem ∧ out.pc = s.pc + BitVec.ofNat 64 (18 + byteMaskOpBytes i)
  rw [program]
  simp only [runDecoded, List.foldl_cons, List.foldl_nil, scalar, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step]
  refine ⟨?_, ?_, rfl, ?_⟩
  · funext j
    have nz := (general j).1
    have nt := (general j).2
    by_cases a : j = swap.left
    · subst j
      simp [transposeWords, WordSwap.transform, swapWords, left, right, leftZero, rightZero, leftTemp, rightTemp, other,
        other.symm, leftTemp.symm, rightTemp.symm, maskReg, maskZero, maskTemp, maskValue, distance]
      ac_rfl
    · by_cases b : j = swap.right
      · subst j
        simp [transposeWords, WordSwap.transform, swapWords, a, left, right, leftZero, rightZero, leftTemp, rightTemp, other,
          other.symm, leftTemp.symm, rightTemp.symm, maskReg, maskZero, maskTemp, maskValue, distance]
        ac_rfl
      · simp [transposeWords, WordSwap.transform, swapWords, a, b, nz, nt, lhs j a, rhs j b]
  · intro r scratch outside
    by_cases zero : r = 0#5
    · subst r
      rfl
    · have notLeft : r ≠ left := outside swap.left
      have notRight : r ≠ right := outside swap.right
      simp [zero, scratch, notLeft, notRight]
  · by_cases compressed : i.val < 8 <;> simp [byteMaskOpBytes, compressed, BitVec.add_assoc]

end Crypto.AES128CTR.RISCV64
