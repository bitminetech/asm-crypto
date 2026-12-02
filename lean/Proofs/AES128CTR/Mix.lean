import Proofs.AES128CTR.Sbox

namespace Crypto.AES128CTR

/-- The seven terms of the ShiftRows mask used by the native mix routine. -/
def shiftRowsPlane (word : BitVec 64) : BitVec 64 :=
  (word &&& 0x1111111111111111#64) |||
  ((word >>> 4) &&& 0x0222022202220222#64) |||
  ((word <<< 12) &&& 0x2000200020002000#64) |||
  ((word >>> 8) &&& 0x0044004400440044#64) |||
  ((word <<< 8) &&& 0x4400440044004400#64) |||
  ((word >>> 12) &&& 0x0008000800080008#64) |||
  ((word <<< 4) &&& 0x8880888088808880#64)

def rotatedRowIndex (i : Nat) : Nat :=
  16 * (i / 16) + i % 4 + 4 * ((i % 16 / 4 + i % 4) % 4)

set_option maxHeartbeats 5000000 in
theorem shiftRowsPlane_at (word : BitVec 64) (i : Fin 64) :
    (shiftRowsPlane word).getLsbD i.val = word.getLsbD (rotatedRowIndex i.val) := by
  fin_cases i <;> simp [shiftRowsPlane, rotatedRowIndex]

def rotateOne (word : BitVec 64) : BitVec 64 :=
  ((word >>> 1) &&& 0x7777777777777777#64) ||| ((word <<< 3) &&& 0x8888888888888888#64)

def rotateTwo (word : BitVec 64) : BitVec 64 :=
  ((word >>> 2) &&& 0x3333333333333333#64) ||| ((word <<< 2) &&& 0xCCCCCCCCCCCCCCCC#64)

def columnLane (column : Fin 16) (row : Fin 4) : Nat := 4 * column.val + row.val

def rowPlus (row : Fin 4) (i : Nat) : Fin 4 := ⟨(row.val + i) % 4, Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 5000000 in
theorem rotateOne_at (word : BitVec 64) (column : Fin 16) (row : Fin 4) :
    (rotateOne word).getLsbD (columnLane column row) =
      word.getLsbD (columnLane column (rowPlus row 1)) := by
  fin_cases column <;> fin_cases row <;> simp [rotateOne, columnLane, rowPlus]

set_option maxHeartbeats 5000000 in
theorem rotateTwo_at (word : BitVec 64) (column : Fin 16) (row : Fin 4) :
    (rotateTwo word).getLsbD (columnLane column row) =
      word.getLsbD (columnLane column (rowPlus row 2)) := by
  fin_cases column <;> fin_cases row <;> simp [rotateTwo, columnLane, rowPlus]

def mixColumns (a : Planes 64) : Planes 64 :=
  let u := fun i => rotateOne (a i)
  let t := xorPlanes a u
  xorPlanes (xorPlanes (timesX t) u) (fun i => rotateTwo (t i))

def mixRound (data key : Planes 64) (columns : Bool) : Planes 64 :=
  let shifted := fun i => shiftRowsPlane (data i)
  xorPlanes (if columns then mixColumns shifted else shifted) key

theorem atLane_xorPlanes (a b : Planes width) (lane : Nat) :
    atLane (xorPlanes a b) lane = xorPlanes (atLane a lane) (atLane b lane) := by
  funext i
  exact laneBit_xor (a i) (b i) lane

theorem atLane_rotateOne (a : Planes 64) (column : Fin 16) (row : Fin 4) :
    atLane (fun i => rotateOne (a i)) (columnLane column row) =
      atLane a (columnLane column (rowPlus row 1)) := by
  funext i
  exact congrArg BitVec.ofBool (rotateOne_at (a i) column row)

theorem atLane_rotateTwo (a : Planes 64) (column : Fin 16) (row : Fin 4) :
    atLane (fun i => rotateTwo (a i)) (columnLane column row) =
      atLane a (columnLane column (rowPlus row 2)) := by
  funext i
  exact congrArg BitVec.ofBool (rotateTwo_at (a i) column row)

theorem mixColumns_at (a : Planes 64) (column : Fin 16) (row : Fin 4) :
    let p := fun shift => atLane a (columnLane column (rowPlus row shift))
    atLane (mixColumns a) (columnLane column row) =
      xorPlanes (xorPlanes (timesX (xorPlanes (p 0) (p 1))) (p 1)) (xorPlanes (p 2) (p 3)) := by
  have zero : rowPlus row 0 = row := Fin.ext (by simp [rowPlus, Nat.mod_eq_of_lt row.isLt])
  have twice : rowPlus (rowPlus row 2) 1 = rowPlus row 3 := by
    apply Fin.ext
    change ((row.val + 2) % 4 + 1) % 4 = (row.val + 3) % 4
    omega
  simp only [mixColumns, atLane_xorPlanes, atLane_timesX, atLane_rotateOne, atLane_rotateTwo, zero, twice]

open EthLib.Cryptography.Aes (mul xtimes)

private theorem mulSmall (a : UInt8) :
    mul 1 a = a ∧ mul 2 a = xtimes a ∧ mul 3 a = (xtimes a ^^^ a) := by
  have checked := every_byte (p := fun b =>
    (mul 1 b == b) && (mul 2 b == xtimes b) && (mul 3 b == (xtimes b ^^^ b)))
    (by decide +kernel) a
  simpa [Bool.and_eq_true, and_assoc] using checked

private theorem timesX_xor (a b : Planes 1) :
    timesX (xorPlanes a b) = xorPlanes (timesX a) (timesX b) := by
  funext i
  fin_cases i <;> simp [timesX, xorPlanes, Vector.get] <;> ac_rfl

private theorem xtimes_xor (a b : UInt8) : xtimes (a ^^^ b) = xtimes a ^^^ xtimes b := by
  calc
    xtimes (a ^^^ b) = laneByte (timesX (xorPlanes (bytePlanes a) (bytePlanes b))) := by
      rw [laneByte_timesX, laneByte_xorPlanes, laneByte_bytePlanes, laneByte_bytePlanes]
    _ = xtimes a ^^^ xtimes b := by
      rw [timesX_xor, laneByte_xorPlanes, laneByte_timesX, laneByte_timesX, laneByte_bytePlanes, laneByte_bytePlanes]

theorem laneByte_mixColumns (a : Planes 64) (column : Fin 16) (row : Fin 4) :
    let b := fun i => laneByte (atLane a (columnLane column (rowPlus row i)))
    laneByte (atLane (mixColumns a) (columnLane column row)) =
      mul 2 (b 0) ^^^ mul 3 (b 1) ^^^ b 2 ^^^ b 3 := by
  simp only [mixColumns_at, laneByte_xorPlanes, laneByte_timesX, xtimes_xor]
  rw [(mulSmall _).2.1, (mulSmall _).2.2]
  simp only [UInt8.xor_assoc]

/-- Interpret one of the four independent lanes as a FIPS 197 block. -/
def blockInPlanes (a : Planes 64) (block : Fin 4) : EthLib.Cryptography.Aes.Block :=
  Vector.ofFn fun i => laneByte (atLane a (16 * block.val + i.val))

theorem blockInPlanes_xor (a b : Planes 64) (block : Fin 4) :
    blockInPlanes (xorPlanes a b) block =
      EthLib.Cryptography.Aes.addRoundKey (blockInPlanes a block) (blockInPlanes b block) := by
  apply Vector.ext
  intro i hi
  simp only [blockInPlanes, Vector.getElem_ofFn, atLane_xorPlanes, laneByte_xorPlanes,
    EthLib.Cryptography.Aes.addRoundKey, EthLib.Base.xorBytes, Vector.getElem_zipWith]

theorem blockInPlanes_substitute (a : Planes 64) (block : Fin 4) :
    blockInPlanes (substitute a) block = EthLib.Cryptography.Aes.subBytes (blockInPlanes a block) := by
  apply Vector.ext
  intro i hi
  have fit : 16 * block.val + i < 64 := by have := block.isLt; omega
  simp only [blockInPlanes, EthLib.Cryptography.Aes.subBytes, Vector.getElem_ofFn, Vector.getElem_map]
  exact substitute_lane a fit

theorem blockInPlanes_shiftRows (a : Planes 64) (block : Fin 4) :
    blockInPlanes (fun i => shiftRowsPlane (a i)) block =
      EthLib.Cryptography.Aes.shiftRows (blockInPlanes a block) := by
  apply Vector.ext
  intro i hi
  simp only [blockInPlanes, EthLib.Cryptography.Aes.shiftRows, Vector.getElem_ofFn]
  apply congrArg laneByte
  funext plane
  have fit : 16 * block.val + i < 64 := by have := block.isLt; omega
  change BitVec.ofBool ((shiftRowsPlane (a plane)).getLsbD (16 * block.val + i)) = _
  rw [shiftRowsPlane_at (a plane) ⟨16 * block.val + i, fit⟩]
  have index : rotatedRowIndex (16 * block.val + i) =
      16 * block.val + (i % 4 + 4 * ((i / 4 + i % 4) % 4)) := by
    unfold rotatedRowIndex
    omega
  rw [index]
  rfl

private theorem mixedWord (b : EthLib.Cryptography.Aes.Word) (row : Fin 4) :
    (EthLib.Cryptography.Aes.mulWord #v[2, 1, 1, 3] b)[row.val] =
      mul 2 (b[(rowPlus row 0).val]) ^^^ mul 3 (b[(rowPlus row 1).val]) ^^^
      b[(rowPlus row 2).val] ^^^ b[(rowPlus row 3).val] := by
  fin_cases row <;>
    simp [EthLib.Cryptography.Aes.mulWord, rowPlus, (mulSmall _).1] <;>
    ac_rfl

theorem blockInPlanes_mixColumns (a : Planes 64) (block : Fin 4) :
    blockInPlanes (mixColumns a) block =
      EthLib.Cryptography.Aes.mixColumns (blockInPlanes a block) := by
  apply Vector.ext
  intro i hi
  let column : Fin 16 := ⟨4 * block.val + i / 4, by have := block.isLt; omega⟩
  let row : Fin 4 := ⟨i % 4, Nat.mod_lt _ (by decide)⟩
  have lane : columnLane column row = 16 * block.val + i := by
    dsimp [columnLane, column, row]
    omega
  simp only [blockInPlanes, Vector.getElem_ofFn]
  rw [← lane, laneByte_mixColumns]
  simp only [EthLib.Cryptography.Aes.mixColumns, EthLib.Cryptography.Aes.mixColumnsWith,
    Vector.getElem_ofFn]
  change _ = (EthLib.Cryptography.Aes.mulWord #v[2, 1, 1, 3]
    (EthLib.Cryptography.Aes.column (blockInPlanes a block) ⟨i / 4, by omega⟩))[row.val]
  rw [mixedWord]
  simp only [EthLib.Cryptography.Aes.column, Vector.getElem_ofFn, blockInPlanes]
  have index (j : Fin 4) : columnLane column j = 16 * block.val + (j.val + 4 * (i / 4)) := by
    dsimp only [columnLane, column]
    omega
  simp only [index]

theorem blockInPlanes_mixRound (data key : Planes 64) (block : Fin 4) (columns : Bool) :
    blockInPlanes (mixRound data key columns) block =
      let shifted := EthLib.Cryptography.Aes.shiftRows (blockInPlanes data block)
      EthLib.Cryptography.Aes.addRoundKey
        (if columns then EthLib.Cryptography.Aes.mixColumns shifted else shifted)
        (blockInPlanes key block) := by
  cases columns <;>
    simp [mixRound, blockInPlanes_xor, blockInPlanes_mixColumns, blockInPlanes_shiftRows]

end Crypto.AES128CTR
