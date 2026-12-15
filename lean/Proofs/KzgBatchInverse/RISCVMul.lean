import Proofs.KzgBatchInverse.Pass
import Proofs.KzgFrMul.RISCVEqual

namespace Crypto.Kzg.BatchInverse.RISCV64.Multiply
open Crypto.Baseline (Address Region)
open Crypto.Kzg.FrInverse (encodeValue encode_mul)
open Crypto.Kzg.FrMul.RISCV64
open EthLib.Cryptography.Bls (Fr)

set_option maxRecDepth 26000
set_option maxHeartbeats 3800000
variable {base : Address}

open Crypto.Poly1305.RISCV64 (execute)

theorem stack_effect (c : Invocation base) :
    Outside (stackRegion c.cpu) c.cpu.mem (savedMemory c.cpu) :=
  save_outside c.cpu c.regions.stack

theorem effect (c : Invocation base) (a b : Fr)
    (l : residue c.cpu.mem (leftRegion c.cpu).base = encodeValue a)
    (r : residue c.cpu.mem (rightRegion c.cpu).base = encodeValue b) :
    Stored (resultRegion c.cpu) (savedMemory c.cpu) (execute program c.cpu).mem (encodeValue (a*b)) := by
  obtain ⟨w,run⟩ := serial_effect _ c.inputs
  have answer := run.refer
  have left := load_limbs_outside c.cpu c.regions.stack _ c.regions.left c.regions.leftSeparate
    (by change 32 ≤ 32;decide)
  have right := load_limbs_outside c.cpu c.regions.stack _ c.regions.right c.regions.rightSeparate
    (by change 32 ≤ 32;decide)
  unfold leftRegion at left
  unfold rightRegion at right
  dsimp only at left right
  rw [left,right] at answer
  change w.value = Crypto.Kzg.FrMul.referenceValue (residue c.cpu.mem (leftRegion c.cpu).base)
    (residue c.cpu.mem (rightRegion c.cpu).base) at answer
  rw [l,r,encode_mul] at answer
  rw [run.memory,← answer]
  exact stored_limbs _ _ c.regions.result rfl w

end Crypto.Kzg.BatchInverse.RISCV64.Multiply
