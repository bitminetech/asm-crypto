import Proofs.X25519.RISCV64Frame
import Proofs.X25519.RISCV64SwapMask
import Proofs.X25519.DecodeWords
import Proofs.X25519Invert.ARM64EntryValue

namespace Crypto.X25519.Ladder.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.X25519.Add (Words)
open Crypto.X25519.Add.ARM64 (readWords storeWords)

def setDestination : Op := scalar (.add 18 0 12) 2

def loadSecret (r : Reg) (off : Addr) : Op := scalar (.load .double 5 r off) 4

def spill (r : Reg) (off : Addr) (len : Nat := 2) : Op := scalar (.store .double r 2 off) len

def scalarClampLow : Op := scalar (.andi 5 5 (-8#64)) 4

def dropHighBit : List Op := [scalar (.slli 5 5 1) 2, scalar (.srli 5 5 1) 4]

def setHighBit : List Op :=
  [scalar (.addi 6 0 1) 2, scalar (.slli 6 6 62) 2, scalar (.or 5 5 6) 4]

def scalarCopy : List Op :=
  [setDestination, loadSecret 10 0, scalarClampLow, spill 5 0,
    loadSecret 10 8, spill 5 8, loadSecret 10 16, spill 5 16, loadSecret 10 24] ++
    dropHighBit ++ setHighBit ++ [spill 5 24]

def coordinateCopy : List Op :=
  [loadSecret 11 0, spill 5 32, spill 5 128,
    loadSecret 11 8, spill 5 40, spill 5 136,
    loadSecret 11 16, spill 5 48, spill 5 144, loadSecret 11 24] ++
    dropHighBit ++ [spill 5 56, spill 5 152]

def pointSetup : List Op :=
  [scalar (.addi 5 0 1) 2, spill 5 160, spill 0 168, spill 0 176, spill 0 184,
    spill 5 64, spill 0 72, spill 0 80, spill 0 88, spill 0 96, spill 0 104, spill 0 112, spill 0 120,
    scalar (.addi 20 0 0) 2, scalar (.addi 19 0 254) 4]

theorem init_bytes :
    ((instructions.drop 14).take 15).mapM decodeChunk = some scalarCopy ∧
    ((instructions.drop 29).take 14).mapM decodeChunk = some coordinateCopy ∧
    ((instructions.drop 43).take 15).mapM decodeChunk = some pointSetup := by
  decide +kernel

private theorem lower_high (x : Addr) :
    (x <<< (1 : Nat)) >>> (1 : Nat) = x &&& 0x7fffffffffffffff#64 := by
  bv_kernel

set_option maxRecDepth 8192 in
theorem setup_points (s : CPU) :
    let t := run pointSetup s
    let one : Words := ⟨1, 0, 0, 0⟩
    let zero : Words := ⟨0, 0, 0, 0⟩
    t.mem = storeWords (storeWords (storeWords s.mem (s.reg 2 + 160) one) (s.reg 2 + 64) one)
        (s.reg 2 + 96) zero ∧
      t.reg 2 = s.reg 2 ∧ t.reg 18 = s.reg 18 ∧ t.reg 19 = 254#64 ∧ t.reg 20 = 0#64 ∧
      t.pc = s.pc + 32#64 := by
  simp (config := {decide := true}) [pointSetup, run, spill, scalar, Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Width.store, CPU.write, CPU.advance, CPU.put, CPU.reg, storeWords, BitVec.add_assoc]

private def clampCode (i : Fin 4) : List Op :=
  (if i.val = 0 then [scalarClampLow] else []) ++ (if i.val = 3 then dropHighBit ++ setHighBit else [])

def scalarStage (i : Fin 4) : List Op :=
  let off := BitVec.ofNat 64 (8 * i.val)
  [loadSecret 10 off] ++ clampCode i ++ [spill 5 off]

def coordinateStage (i : Fin 4) : List Op :=
  [loadSecret 11 (BitVec.ofNat 64 (8 * i.val))] ++ (if i.val = 3 then dropHighBit else []) ++
    [spill 5 (BitVec.ofNat 64 (32 + 8 * i.val)), spill 5 (BitVec.ofNat 64 (128 + 8 * i.val))]

theorem copy_stages :
    scalarCopy = [setDestination] ++ scalarStage 0 ++ scalarStage 1 ++ scalarStage 2 ++ scalarStage 3 ∧
    coordinateCopy = coordinateStage 0 ++ coordinateStage 1 ++ coordinateStage 2 ++ coordinateStage 3 := by
  decide +kernel

def wordTransform (i : Fin 4) (x : Addr) : Addr :=
  if i.val = 0 then x &&& (-8#64)
  else if i.val = 3 then (x &&& 0x7fffffffffffffff#64) ||| 0x4000000000000000#64
  else x

set_option maxRecDepth 8192 in
theorem scalar_stage (s : CPU) (i : Fin 4) :
    let t := run (scalarStage i) s
    let off := BitVec.ofNat 64 (8 * i.val)
    t.mem = s.mem.write64 (s.reg 2 + off) (wordTransform i (s.mem.read64 (s.reg 10 + off))) ∧
      t.reg 2 = s.reg 2 ∧ t.reg 10 = s.reg 10 ∧ t.reg 11 = s.reg 11 ∧ t.reg 18 = s.reg 18 ∧
      t.pc = s.pc + BitVec.ofNat 64 (if i.val = 0 then 10 else if i.val = 3 then 20 else 6) := by
  obtain ⟨i, hi⟩ := i
  interval_cases i <;>
    simp (config := {decide := true}) [scalarStage, clampCode, run, scalarClampLow, loadSecret, spill,
      dropHighBit, setHighBit, scalar, Op.step, Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load,
      Crypto.RISCV64.Width.store, CPU.reg, CPU.put, CPU.advance, CPU.write, BitVec.add_assoc,
      wordTransform, lower_high]

set_option maxRecDepth 8192 in
theorem coordinate_stage (s : CPU) (i : Fin 4) :
    let t := run (coordinateStage i) s
    let raw := s.mem.read64 (s.reg 11 + BitVec.ofNat 64 (8 * i.val))
    let value := if i.val = 3 then raw &&& 0x7fffffffffffffff#64 else raw
    t.mem = (s.mem.write64 (s.reg 2 + BitVec.ofNat 64 (32 + 8 * i.val)) value).write64
        (s.reg 2 + BitVec.ofNat 64 (128 + 8 * i.val)) value ∧
      t.reg 2 = s.reg 2 ∧ t.reg 11 = s.reg 11 ∧ t.reg 18 = s.reg 18 ∧
      t.pc = s.pc + BitVec.ofNat 64 (if i.val = 3 then 14 else 8) := by
  obtain ⟨i, hi⟩ := i
  interval_cases i <;>
    simp (config := {decide := true}) [coordinateStage, run, loadSecret, spill,
      dropHighBit, scalar, Op.step, Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load,
      Crypto.RISCV64.Width.store, CPU.reg, CPU.put, CPU.advance, CPU.write, BitVec.add_assoc,
      lower_high]

end Crypto.X25519.Ladder.RISCV64
