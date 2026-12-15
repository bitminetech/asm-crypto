import Proofs.KzgBatchInverse.Pass
import Proofs.KzgFrInverse.RISCVQualified

namespace Crypto.Kzg.BatchInverse.RISCV64.Inversion
open Crypto.Baseline (Address Region)
open Crypto.Kzg.FrInverse (encodeValue decodeValue decode_encodeValue inverse_power)
open EthLib.Cryptography.Bls (Fr)
open Crypto.RISCV64 (CPU)
open Crypto.Kzg.FrPow.RISCV64
open Crypto.Kzg.FrInverse.Qualified.RISCV64 (entered entered_result entered_saved entered_mem)

set_option maxRecDepth 32000
set_option maxHeartbeats 700000
variable {base : Address}

abbrev Call (base : Address) := Crypto.Kzg.FrPow.RISCV64.Inverse.Invocation base

abbrev result (c : Call base) := serial c.child.cpu

theorem destination (c : Call base) : resultArea c.child.cpu = ⟨(c.cpu.reg 11#5),32⟩ := by
  rw [c.childCPU,resultArea]
  exact congrArg (fun p => Region.mk p 32) (entered_result c.cpu)

private theorem output_value (c : Call base) (t : CPU) (run : SerialResult c.child t) (x : Fr) (input : residue c.cpu.mem (c.cpu.reg 10#5) = encodeValue x) :
    residue t.mem (c.cpu.reg 11#5) = encodeValue x.inverse := by
  have raw := run.result
  have src : originalFr c.child.cpu = x := by
    rw [c.childCPU,originalFr,sourceArea]
    rw [entered_mem,entered_saved c.cpu 10#5 (by decide) (by decide)]
    exact (congrArg decodeValue input).trans (decode_encodeValue x)
  rw [answer,src,c.exponent,← inverse_power] at raw
  rw [destination] at raw
  exact raw

private theorem output_frame (c : Call base) (t : CPU) (run : SerialResult c.child t) (p : Address) (outside : ¬(totalStack c.child.cpu).Contains p)
    (other : ¬Region.Contains ⟨(c.cpu.reg 11#5),32⟩ p) :
    t.mem.cells p = c.cpu.mem.cells p := by
  have same := run.frame p outside (by rw [destination];exact other)
  refine same.trans ?_
  rw [c.childCPU,entered_mem]

theorem value (c : Call base) (x : Fr) (input : residue c.cpu.mem (c.cpu.reg 10#5) = encodeValue x) :
    residue (result c).mem (c.cpu.reg 11#5) = encodeValue x.inverse :=
  output_value c _ c.child.serial_result.2 x input

theorem frame (c : Call base) (p : Address) (outside : ¬(totalStack c.child.cpu).Contains p)
    (other : ¬Region.Contains ⟨c.cpu.reg 11#5,32⟩ p) :
    (result c).mem.cells p = c.cpu.mem.cells p :=
  by unfold result;exact output_frame c (serial c.child.cpu) c.child.serial_result.2 p outside other

end Crypto.Kzg.BatchInverse.RISCV64.Inversion
