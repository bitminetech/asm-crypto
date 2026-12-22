import Proofs.Secp256k1Sign.Pack
import Proofs.Secp256k1Sign.RISCVResidueReplay
import Proofs.Secp256k1Sign.RISCVCopyLinked

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps

set_option maxRecDepth 24000
set_option maxHeartbeats 3600000

def packCode := fetchWords 808 4 ++ storeWords 744 4 4
def selectCode := qualify false ++ pick
def sWords (s : CPU) := readLimbs s.mem (s.reg 2 + 808#64)

private theorem fetch_prior (s : CPU) : (runOps (fetchWords 808 4) s).reg 23 = s.reg 23 := by
  simp (config := {decide := true}) [fetchWords,runOps,scalar,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.advance,CPU.reg,CPU.put,BitVec.add_assoc]

attribute [local irreducible] runOps

structure Packed (s t : CPU) : Prop where
  slot : Stored s.mem t.mem (s.reg 2 + 744#64) (sWords s).value
  words : scalarWords t = sWords s
  pc : t.pc = s.pc + 32#64
  stack : t.reg 2 = s.reg 2
  valid : t.reg 22 = s.reg 22
  prior : t.reg 23 = s.reg 23
  winner : t.reg 20 = s.reg 20
  output : t.reg 19 = s.reg 19
  counter : t.reg 21 = s.reg 21
  pool : t.reg 25 = s.reg 25

theorem pack_effect (s : CPU) :
    Packed s (runOps packCode s) := by
  let u := runOps (fetchWords 808 4) s
  have f : Fetched s u 808 4 := fetch_effect s 808 4
  have d := store_effect 744 4 4 u
  have value : scalarWords u = sWords s := f.words
  rw [packCode,run_append]
  change Packed s (runOps (storeWords 744 4 4) u)
  have mem := d.memory
  rw [f.memory,f.stack,value] at mem
  constructor
  · exact store_limbs mem
  · rw [← value];simp only [scalarWords,CPU.reg,d.saved]
  · rw [d.pc,f.pc,BitVec.add_assoc];rfl
  all_goals simp only [CPU.reg,d.saved]
  · exact f.stack
  · exact f.valid
  · exact fetch_prior s
  · exact f.selected
  · exact f.output
  · exact f.counter
  · exact f.table

end Crypto.Secp256k1.Sign.RISCV64
