import Proofs.KzgBatchInverse.Pass
import Proofs.KzgFrInverse.ARMQualified

namespace Crypto.Kzg.BatchInverse.ARM64.Inversion
open Crypto.Baseline (Address Region)
open Crypto.Kzg.FrInverse (encodeValue decodeValue decode_encodeValue inverse_power)
open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.FrPow.ARM64
open Crypto.Kzg.FrInverse.Qualified.ARM64 (entered)
open Arm64 (State)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000
variable {base : Address}

abbrev Call (base : Address) := Crypto.Kzg.FrInverse.Qualified.ARM64.Invocation base

def result (c : Call base) := powerResult c.child.cpu

theorem destination (c : Call base) : resultRegion c.child.cpu = ⟨(c.cpu.readReg64 .x1),32⟩ := by
  rw [c.childCPU,resultRegion]
  rw [Crypto.Kzg.FrInverse.Qualified.ARM64.entered_result]

theorem value (c : Call base) (x : Fr) (input : residue c.cpu.mem (c.cpu.readReg64 .x0) = encodeValue x) :
    residue (result c).mem (c.cpu.readReg64 .x1) = encodeValue x.inverse := by
  have raw := c.child.execute.raw

  have src : inputValue c.child.cpu = encodeValue x := by
    rw [c.childCPU]
    exact input
  rw [src,decode_encodeValue,c.exponent,← inverse_power] at raw
  unfold resultValue at raw
  rw [destination] at raw
  exact raw

theorem frame (c : Call base) (p : Address) (outside : ¬(scratchRegion c.child.cpu).Contains p)
    (other : ¬Region.Contains ⟨(c.cpu.readReg64 .x1),32⟩ p) :
    (result c).mem.cells p = c.cpu.mem.cells p := by
  have same := c.child.execute.frame p outside (by rw [destination];exact other)
  refine same.trans ?_
  rw [c.childCPU]
  rfl

end Crypto.Kzg.BatchInverse.ARM64.Inversion
