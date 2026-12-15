import Proofs.KzgBatchInverse.RISCVConstants
import Proofs.KzgBatchInverse.RISCVMulCall
import Proofs.KzgBatchInverse.RISCVMul

namespace Crypto.Kzg.BatchInverse.RISCV64.Multiply
open Crypto.Baseline (Address Region)
open Crypto.Kzg.FrMul.RISCV64
open Crypto.Kzg.FrMul (negInverse)
open Crypto.Kzg.FrSub (modulus modulusWords)
open Crypto.Kzg.FrInverse (encodeValue encoded_canonical)
open EthLib.Cryptography.Bls (Fr)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (loaded execute)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Kzg.FrMul (riscvInstructions riscvModulusOffset riscvFetchSuffix)

set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
open Inversion (powerAt Constants)

def address (base : Address) := Crypto.Kzg.FrPow.RISCV64.productBase (powerAt base)

structure Parameters (r : Request) (f : Stack) (base : Address) (s : CPU) : Prop where
  layout : Layout r f
  pc : s.pc = (address base)
  stack : s.reg 2 = f.low
  room : 80 ≤ f.child
  link : (s.reg 1).toNat % 2 = 0
  suffix : ∀ i : Fin 2, s.mem.read8 ((address base) + BitVec.ofNat 64 (byteLength riscvInstructions + i.val)) =
    riscvFetchSuffix[i.val]!.toBitVec
  read : ∀ p, available r f p → s.mem.canRead p 1 = true
  write : ∀ p, f.area.Contains p → s.mem.canWrite p 1 = true

variable {r : Request} {f : Stack} {base : Address} {s : CPU}

theorem admit (c : Constants f base s) (h : Parameters r f base s) :
    Support r f (address base) s := by
  have eq : constantRegion s = Crypto.Kzg.FrPow.RISCV64.modulusArea (powerAt base) := by
    unfold constantRegion poolAddress
    rw [h.pc]
    rfl
  refine ⟨h.layout,h.pc,h.stack,h.room,h.link,c.code.bytes .multiply,c.codeValid .multiply,
    c.codeAlignment .multiply,c.exec .multiply,h.suffix,c.codeAway .multiply,?_,?_,?_,?_,?_,?_,
    h.read,h.write⟩
  · rw [eq];exact c.poolAway
  · rw [eq];exact c.poolExtent
  · rw [eq];exact c.poolAligned
  · rw [eq];exact c.poolRead
  · unfold poolAddress;rw [h.pc];exact c.modulusMatch
  · unfold poolAddress;rw [h.pc];exact c.inverseMatch

end Crypto.Kzg.BatchInverse.RISCV64.Multiply
