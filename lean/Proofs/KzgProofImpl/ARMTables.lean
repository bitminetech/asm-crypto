import Proofs.KzgBatchInverse.ARMConstants
import Proofs.KzgProofImpl.Frozen
import Proofs.KzgProofImpl.ARMLinked
import Proofs.BlsFp2Inverse.ARMStage

namespace Crypto.Kzg.ProofImpl.ARM64.Inversion
open Crypto.Kzg.BatchInverse (Stack exec_of_perm)
open Crypto.Kzg.BatchInverse.ARM64.Inversion
open Crypto.Kzg.FrPow.ARM64
open Crypto.Kzg.FrInverse (encodeValue encoded_canonical)
open EthLib.Cryptography.Bls (Fr)
open Arm64 (State)
open Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_valid)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister writeWords_canRead writeWords_canWrite)
open Crypto.Kzg.FrInverse (oneWords)
open Crypto.Kzg.FrInverse.ARM64 (read_block write_block write_other_word write_other_words)
open Crypto.Kzg.FrSub (modulus modulusWords)
open Crypto.Kzg.FrMul (negInverse)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs wordAt)


set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

open Crypto.Kzg.FrInverse (inverseExponent)
open Crypto.Kzg.FrPow (ExponentWords)

structure Separate (r : Request) (base : Address) : Prop where
  one : Frozen r (oneRegion (powerAt base))
  pool : Frozen r (constantsRegion (powerAt base))
  exp : Frozen r (Crypto.Kzg.BatchInverse.ARM64.Inversion.exponent base)

variable {r : Request} {f : Stack} {base entry : Address} {s t : State} {es : List (Crypto.ARM64.Imported.InstructionObservation)}

theorem advance (c : Constants f base s) (d : Separate r base)
    (path : Crypto.ARM64.Linked.LinkedExecution (Crypto.Kzg.ProofImpl.ARM64.imageAt entry) s es t)
    (fixed : Unchanged r f s.mem t.mem) : Constants f base t := by
  have one : readLimbs t.mem (oneRegion (powerAt base)).base = readLimbs s.mem (oneRegion (powerAt base)).base :=
    fixed.limbs c.oneValid c.oneAway d.one (Nat.le_refl _)
  have exp : readLimbs t.mem (Crypto.Kzg.BatchInverse.ARM64.Inversion.exponent base).base = readLimbs s.mem (Crypto.Kzg.BatchInverse.ARM64.Inversion.exponent base).base :=
    fixed.limbs c.exponentValid c.expAway d.exp (Nat.le_refl _)
  have pool : readLimbs t.mem (constantsRegion (powerAt base)).base = readLimbs s.mem (constantsRegion (powerAt base)).base :=
    fixed.limbs c.constantsValid c.poolAway d.pool (by change 32 ≤ 40;decide)
  have inv : t.mem.read64 ((constantsRegion (powerAt base)).base + 32#64) = s.mem.read64 ((constantsRegion (powerAt base)).base + 32#64) :=
    fixed.word c.constantsValid c.poolAway d.pool 32 (Nat.le_refl _)
  exact {
    invCode := path.keeps_code c.invCode
    invExtent := c.invExtent
    invAway := c.invAway
    code := path.keeps_code c.code
    multiply := path.keeps_code c.multiply
    exponentAligned := c.exponentAligned
    codeValid := c.codeValid
    multiplyValid := c.multiplyValid
    constantsValid := c.constantsValid
    constantsAligned := c.constantsAligned
    oneValid := c.oneValid
    exponentValid := c.exponentValid
    readExponent := fun p hp => Crypto.BlsFp2Inverse.ARM64.keeps_read path p 1 (c.readExponent p hp)
    readOne := fun p hp => Crypto.BlsFp2Inverse.ARM64.keeps_read path p 1 (c.readOne p hp)
    readConstants := fun p hp => Crypto.BlsFp2Inverse.ARM64.keeps_read path p 1 (c.readConstants p hp)
    oneValue := one.trans c.oneValue
    constantsValue := pool.trans c.constantsValue
    inverseValue := inv.trans c.inverseValue
    codeAway := c.codeAway
    mulAway := c.mulAway
    poolAway := c.poolAway
    oneAway := c.oneAway
    expAway := c.expAway
    literal := by rw [exp];exact c.literal
  }

end Crypto.Kzg.ProofImpl.ARM64.Inversion
