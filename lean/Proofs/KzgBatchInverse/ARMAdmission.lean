import Proofs.KzgBatchInverse.ARMConstants
import Proofs.KzgBatchInverse.ARMMulCall
import Proofs.KzgBatchInverse.ARMMul

namespace Crypto.Kzg.BatchInverse.ARM64.Multiply
open Crypto.Baseline (Address Region)
open Crypto.Kzg.FrMul.ARM64
open Crypto.Kzg.FrMul (negInverse)
open Crypto.Kzg.FrSub (modulus modulusWords)
open Crypto.Kzg.FrInverse (encodeValue encoded_canonical)
open EthLib.Cryptography.Bls (Fr)
open Arm64 (State)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
open Inversion (powerAt Constants)

def address (base : Address) := Crypto.Kzg.FrPow.ARM64.productBase (powerAt base)

structure Parameters (r : Request) (f : Stack) (base : Address) (s : State) : Prop where
  layout : Layout r f
  pc : s.pc = (address base)
  stack : s.sp = f.low
  live : s.status = .Running
  align : s.spAligned = true
  link : (s.readReg64 .lr).toNat % 4 = 0
  read : ∀ p, available r f p → s.mem.canRead p 1 = true
  write : ∀ p, f.area.Contains p → s.mem.canWrite p 1 = true

variable {r : Request} {f : Stack} {base : Address} {s : State}

theorem admit (c : Constants f base s) (h : Parameters r f base s) :
    Support r f (address base) s := by
  exact ⟨h.layout,h.pc,h.stack,h.live,h.align,h.link,c.multiply,c.multiplyValid,c.mulAway,c.poolAway,
    ⟨c.constantsValid,c.readConstants⟩,c.constantsAligned,c.constantsValue,c.inverseValue,h.read,h.write⟩

end Crypto.Kzg.BatchInverse.ARM64.Multiply
