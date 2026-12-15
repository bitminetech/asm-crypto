import Proofs.KzgBatchInverse.Pass
import Proofs.KzgFrInverse.X86Qualified

namespace Crypto.Kzg.BatchInverse.X86_64.Inversion
open Crypto.Baseline (Address Region)
open Crypto.Kzg.FrInverse (encodeValue decodeValue decode_encodeValue inverse_power)
open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.FrPow.X86_64
open Crypto.Kzg.FrPow.X86_64.Inverse (entered)
open Crypto.X86_64 (byteView)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000
variable {base : Address}

abbrev Call (base : Address) := Crypto.Kzg.FrPow.X86_64.Inverse.Invocation base

def result (c : Call base) := serial c.child.cpu

theorem destination (c : Call base) : outputArea c.child.cpu = ⟨(c.cpu.regs.get .rsi),32⟩ := by
  rw [c.childCPU,outputArea]
  simp (config := {decide := true}) [entered,Inverse.located,Inverse.moved]

theorem value (c : Call base) (x : Fr) (input : residue (byteView c.cpu.mem) (c.cpu.regs.get .rdi) = encodeValue x) :
    residue (byteView (result c).mem) (c.cpu.regs.get .rsi) = encodeValue x.inverse := by
  have raw := c.child.finish_result.value
  have src : originalFr c.child.cpu = x := by
    rw [c.childCPU,originalFr,inputArea]
    simp (config := {decide := true}) only [entered,Inverse.located,Inverse.moved,X86.Regs.get_set_ne _ _ _ _ (by decide : X86.GPR.rsi ≠ .rdi),X86.Regs.get_set_ne _ _ _ _ (by decide : X86.GPR.rdx ≠ .rdi)]
    exact (congrArg decodeValue input).trans (decode_encodeValue x)
  rw [answer,src,c.exponent,← inverse_power] at raw
  rw [destination] at raw
  exact raw

theorem frame (c : Call base) (p : Address) (outside : ¬(totalStack c.child.cpu).Contains p)
    (other : ¬Region.Contains ⟨(c.cpu.regs.get .rsi),32⟩ p) :
    (byteView (result c).mem).cells p = (byteView c.cpu.mem).cells p := by
  have same := c.child.finish_result.frame p outside (by rw [destination];exact other)
  refine same.trans ?_
  rw [c.childCPU]
  rfl

end Crypto.Kzg.BatchInverse.X86_64.Inversion
