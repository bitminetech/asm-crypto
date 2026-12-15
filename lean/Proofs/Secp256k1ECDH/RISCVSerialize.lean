import Proofs.Secp256k1ECDH.RISCVEntry
import Proofs.Secp256k1ECDH.RISCVSetup
import Proofs.AES128GHASH.RISCV64.StoreBE
import EthLib.Base.Proofs.ByteOrder

namespace Crypto.Secp256k1.ECDH.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.X25519.Invert.RISCV64 (Op execute scalar)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open AES128GHASH.RV64 (StoredOctets encodedOctet storeOctets store_octets_effect)
open EthLib.Base.ByteOrder (toBE getElem_toBE)

set_option maxRecDepth 17000
set_option maxHeartbeats 4800000

def outputTag : List Op :=
  [scalar (.load .double 5 2 256) 2, scalar (.andi 5 5 1) 4,
   scalar (.addi 6 5 2) 4, scalar (.store .byte 6 18 0) 4]

def parityByte (y : Addr) := ((y &&& 1#64) + 2#64).setWidth 8

def loadCoordinate (off : Addr) : List Op :=
  [scalar (.load .double 14 2 off) 2, scalar (.load .double 15 2 (off + 8#64)) 2,
   scalar (.load .double 16 2 (off + 16#64)) 2, scalar (.load .double 17 2 (off + 24#64)) 2]

def storeWord (r : Reg) (off : Addr) : List Op :=
  (storeOctets r 18#5 31#5 off 8).map .core

def storeCoordinate (off : Addr) : List Op :=
  storeWord 17 off ++ storeWord 16 (off + 8#64) ++ storeWord 15 (off + 16#64) ++ storeWord 14 (off + 24#64)

def successCode : List Op := outputTag ++ loadCoordinate 224 ++ storeCoordinate 1 ++
  [scalar (.addi 10 0 0) 2]

theorem success_bytes : span 146 73 = successCode := by decide +kernel

structure Tagged (s t : CPU) : Prop where
  pc : t.pc = s.pc + 14#64
  output : t.reg 18#5 = s.reg 18#5
  stack : t.reg 2#5 = s.reg 2#5
  memory : t.mem = s.mem.write8 (s.reg 18#5) (parityByte (s.mem.read64 (s.reg 2#5 + 256#64)))

set_option linter.unusedSimpArgs false in
theorem output_tagged (s : CPU) : Tagged s (execute outputTag s) := by
  constructor <;> simp (config := {decide := true}) [outputTag, execute, scalar, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    parityByte, Crypto.RISCV64.Width.load, Crypto.RISCV64.Width.store, CPU.advance, CPU.reg, CPU.put, CPU.write, BitVec.add_assoc]

structure LoadedCoordinate (off : Addr) (s t : CPU) : Prop where
  value : scalarWords t = readLimbs s.mem (s.reg 2#5 + off)
  pc : t.pc = s.pc + 8#64
  output : t.reg 18#5 = s.reg 18#5
  stack : t.reg 2#5 = s.reg 2#5
  memory : t.mem = s.mem

set_option linter.unusedSimpArgs false in
theorem coordinate_loaded (s : CPU) (off : Addr) : LoadedCoordinate off s (execute (loadCoordinate off) s) := by
  constructor <;> simp (config := {decide := true}) [loadCoordinate, execute, scalar, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Width.load, CPU.advance, CPU.reg, CPU.put, CPU.write, scalarWords, readLimbs, BitVec.add_assoc]

private theorem execute_core (ops : List Crypto.AES128CTR.RISCV64.Op) (s : CPU) :
    execute (ops.map Op.core) s = AES128GHASH.RV64.runDecoded ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih => exact ih (op.step s)

theorem stored_word (s : CPU) (r : Reg) (off : Addr) (different : r ≠ 31#5) :
    StoredOctets s (execute (storeWord r off) s) r 18#5 off 8 := by
  rw [storeWord, execute_core]
  exact store_octets_effect _ _ _ _ _ _ (by decide) (by decide) different (by decide)

private theorem octet_matches (w : Addr) (i : Fin 8) :
    encodedOctet w i.val = ((toBE 8 w.toNat).get i).toBitVec := by
  change (w >>> (56 - 8 * i.val)).setWidth 8 = (toBE 8 w.toNat)[i.val].toBitVec
  rw [getElem_toBE]
  apply BitVec.eq_of_toNat_eq
  have width : 8 * (7 - i.val) = 56 - 8 * i.val := by have := i.isLt; omega
  rw [← width]
  change (w.toNat >>> (8 * (7 - i.val))) % 256 = (w.toNat / 256 ^ (7 - i.val) % 256) % 256
  rw [Nat.mod_mod, Nat.shiftRight_eq_div_pow, Nat.pow_mul]

theorem emitted_word (s : CPU) (r : Reg) (off : Addr) (different : r ≠ 31#5) (i : Fin 8) :
    (execute (storeWord r off) s).mem.read8 (s.reg 18#5 + off + BitVec.ofNat 64 i.val) =
      ((toBE 8 (s.reg r).toNat).get i).toBitVec :=
  ((stored_word s r off different).bytes i.val i.isLt).trans (octet_matches _ i)

end Crypto.Secp256k1.ECDH.RISCV64
