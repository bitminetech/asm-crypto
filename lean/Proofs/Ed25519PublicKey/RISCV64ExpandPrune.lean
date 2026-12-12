import Proofs.Ed25519PublicKey.RISCV64NativeCode
import Proofs.Ed25519PublicKey.PruningBytes
import Proofs.ARM64.ImportedMemory

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Instruction)
open Crypto.Poly1305.RISCV64
open Crypto.Ed25519.PublicKey (prunedBytes pruneByte)
open Crypto.ARM64.Imported (read8_write8 cells_write8_outside)

private def narrow (op : Crypto.RISCV64.Op) : NativeOp := .core (.core (.core (scalar op 4)))

def expandPrune : List NativeOp :=
  [narrow (.load .byte 5 8 0#64), narrow (.andi 5 5 0xf8#64), narrow (.store .byte 5 8 0#64),
    narrow (.load .byte 5 8 31#64), narrow (.andi 5 5 0x7f#64),
    .orImmediate 5#5 5#5 0x40#12, narrow (.store .byte 5 8 31#64)]

def expandPruneImage := (Ed25519PublicKeyImage.RISCV64.expand.drop 32).take 7

theorem expandPrune_decodes : expandPruneImage.mapM decodeNative = some expandPrune := by decide +kernel

def runPrune (s : CPU) := expandPrune.foldl (fun t op => op.step t) s

def pruneOutputMemory (s : CPU) : Arm64.Memory :=
  let base := s.reg 8#5
  (s.mem.write8 base (s.mem.read8 base &&& 0xf8#8)).write8 (base + 31#64)
    (((s.mem.read8 (base + 31#64)) &&& 0x7f#8) ||| 0x40#8)

structure ExpandPruneView (s out : CPU) : Prop where
  memory : out.mem = pruneOutputMemory s
  stack : out.reg 2#5 = s.reg 2#5
  output : out.reg 8#5 = s.reg 8#5
  pc : out.pc = s.pc + 28#64

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem runPrune_effect (s : CPU) : ExpandPruneView s (runPrune s) := by
  constructor <;>
    simp (config := {decide := true}) [runPrune, expandPrune, narrow, NativeOp.step,
      Crypto.X25519.Invert.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.step,
      scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Instruction.step, Crypto.RISCV64.Width.load, Crypto.RISCV64.Width.store, pruneOutputMemory,
      CPU.advance, CPU.put, CPU.reg, CPU.write, BitVec.add_assoc]

theorem runPrune_platform (s : CPU) (r : Crypto.RISCV64.Reg) (platform : r = 3#5 ∨ r = 4#5) :
    (runPrune s).reg r = s.reg r := by
  rcases platform with rfl | rfl
  all_goals
    simp (config := {decide := true}) [runPrune, expandPrune, narrow, NativeOp.step,
      Crypto.X25519.Invert.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.step,
      scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Instruction.step, Crypto.RISCV64.Width.load, Crypto.RISCV64.Width.store,
      CPU.advance, CPU.put, CPU.reg, CPU.write, BitVec.add_assoc]

private theorem lowAddress (p : Addr) (i : Fin 32) :
    p + BitVec.ofNat 64 i.val = p ↔ i.val = 0 := by
  have h : p + BitVec.ofNat 64 i.val = p ↔ BitVec.ofNat 64 i.val = 0#64 := by
    simpa using BitVec.add_right_inj (x := BitVec.ofNat 64 i.val) (y := 0#64) p
  exact h.trans ((show ∀ j : Fin 32, (BitVec.ofNat 64 j.val = 0#64) ↔ j.val = 0 by decide +kernel) i)

private theorem highAddress (p : Addr) (i : Fin 32) :
    p + BitVec.ofNat 64 i.val = p + 31#64 ↔ i.val = 31 := by
  rw [BitVec.add_right_inj]
  exact (show ∀ j : Fin 32, (BitVec.ofNat 64 j.val = 31#64) ↔ j.val = 31 by decide +kernel) i

theorem runPrune_reference (s : CPU) (digest : Vector UInt8 64)
    (hash : ∀ i : Fin 64, s.mem.read8 (s.reg 8#5 + BitVec.ofNat 64 i.val) = digest[i.val].toBitVec)
    (i : Fin 32) :
    (runPrune s).mem.read8 (s.reg 8#5 + BitVec.ofNat 64 i.val) = (prunedBytes digest)[i.val].toBitVec := by
  have word := hash (i.castLE (by decide : 32 ≤ 64))
  rw [(runPrune_effect s).memory, pruneOutputMemory]
  simp only [read8_write8, lowAddress, highAddress, prunedBytes, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec,
    digestLowerHalf, UInt8.toBitVec_ofBitVec, pruneByte]
  have start : s.mem.read8 (s.reg 8#5) = digest[0].toBitVec := by simpa using hash ⟨0, by decide⟩
  have tail : s.mem.read8 (s.reg 8#5 + 31#64) = digest[31].toBitVec := hash ⟨31, by decide⟩
  rw [start, tail]
  by_cases first : i.val = 0
  · simp [first]
  · by_cases last : i.val = 31
    · simp [last]
    · simp only [first, last, if_false]
      rw [getElem!_pos digest i.val (by have := i.isLt; omega)]
      exact word

theorem runPrune_outside (s : CPU) (p : Addr)
    (low : p ≠ s.reg 8#5) (high : p ≠ s.reg 8#5 + 31#64) :
    (runPrune s).mem.cells p = s.mem.cells p := by
  rw [(runPrune_effect s).memory, pruneOutputMemory,
    cells_write8_outside _ _ _ _ high, cells_write8_outside _ _ _ _ low]

end Crypto.Ed25519.PublicKey.RISCV64
