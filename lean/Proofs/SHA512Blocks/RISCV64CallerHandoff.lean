import Models.SHA512CallerRebindImage
import Proofs.Poly1305.RISCV64Code
import Proofs.SHA512Block.RISCV64FirstRoundCode
import Proofs.HMACSHA256.ARM64Memory

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.Poly1305.RISCV64 (Op decodeChunk execute)
open Crypto.RISCV64 (CPU Instruction)
open Crypto.SHA512Block.RISCV64 (scalar)
open Crypto.SHA512CallerRebindImage.RISCV64

private def byteOffset (code : List (Array UInt8)) (i : Nat) : Nat :=
  ((code.take i).map Array.size).sum

theorem entryCallSites :
    byteOffset entry 17 = 34 ∧
    decodeChunk entry[17]! = some (.core (.core (.jal 1#5 62#64))) ∧
    byteOffset entry 20 = 42 ∧
    decodeChunk entry[20]! = some (.core (.core (.jal 1#5 134#64))) ∧
    byteOffset entry 23 = 50 ∧
    decodeChunk entry[23]! = some (.core (.core (.jal 1#5 414#64))) := by
  decide +kernel

theorem updateCallSites :
    byteOffset update 45 = 126 ∧
    decodeChunk update[45]! = some (.core (.core (.jal 1#5 482#64))) ∧
    byteOffset update 56 = 158 ∧
    decodeChunk update[56]! = some (.core (.core (.jal 1#5 450#64))) ∧
    byteOffset update 97 = 268 ∧
    decodeChunk update[97]! = some (.core (.core (.jal 1#5 340#64))) := by
  decide +kernel

theorem finalCallSites :
    byteOffset final 38 = 104 ∧
    decodeChunk final[38]! = some (.core (.core (.jal 1#5 216#64))) ∧
    byteOffset final 79 = 236 ∧
    decodeChunk final[79]! = some (.core (.core (.jal 1#5 84#64))) := by
  decide +kernel

def storeCount := scalar (.store .double 12 2 104#64) 2
def pointCount := scalar (.addi 12 2 104#64) 2

theorem countSlotSites :
    (update.drop 43 |>.take 2).mapM decodeChunk = some [storeCount, pointCount] ∧
    (update.drop 54 |>.take 2).mapM decodeChunk = some [storeCount, pointCount] ∧
    (update.drop 95 |>.take 2).mapM decodeChunk = some [storeCount, pointCount] ∧
    (final.drop 36 |>.take 2).mapM decodeChunk = some [storeCount, pointCount] ∧
    (final.drop 77 |>.take 2).mapM decodeChunk = some [storeCount, pointCount] := by
  decide +kernel

theorem count_prepared (s : CPU) :
    let ready := execute [storeCount, pointCount] s
    ready.reg 12#5 = s.reg 2#5 + 104#64 ∧
      ready.mem.read64 (ready.reg 12#5) = s.reg 12#5 ∧ ready.reg 2#5 = s.reg 2#5 := by
  let p := s.reg 2#5 + 104#64
  have act : execute [storeCount, pointCount] s =
      ({s.advance 4 with mem := s.mem.write64 p (s.reg 12#5)}).put 12#5 p := by
    simp [execute, storeCount, pointCount, p, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, CPU.advance, CPU.put, CPU.reg, CPU.write, Crypto.RISCV64.Width.store,
      BitVec.add_assoc]
  rw [act]
  have word := Crypto.HMACSHA256.ARM64.writeWords_word s.mem p (fun _ => s.reg 12#5) 1 0 (by decide) (by decide)
  have load : (s.mem.write64 p (s.reg 12#5)).read64 p = s.reg 12#5 := by
    simpa only [Crypto.HMACSHA256.ARM64.writeWords, Nat.mul_zero,
      show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using word
  constructor
  · rw [Crypto.RISCV64.reg_put, if_pos rfl]
    rfl
  · rw [Crypto.RISCV64.reg_put, if_pos rfl]
    refine ⟨load, ?_⟩
    rw [Crypto.RISCV64.reg_put, if_neg (by decide), if_neg (by decide)]
    rfl

end Crypto.SHA512Blocks.RISCV64.Caller
