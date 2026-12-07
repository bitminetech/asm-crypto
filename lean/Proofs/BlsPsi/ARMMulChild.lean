import Proofs.BlsPsi.ARMLinked
import Proofs.BlsFp6Mul.ARMLeafMul
import Proofs.BlsFp6Mul.ARMWordValue
import Proofs.BlsPsi2.Layout

namespace Crypto.BlsPsi.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.BlsFp6Mul.ARM64 (packed_coefficients encoded_representation)
open Crypto.BlsFp6Mul (product_reference)

namespace Mul
export Crypto.BlsFp6Mul.ARM64.LeafMul (Invocation full_serial)
export Crypto.BlsFp2Mul.ARM64 (code values result left right stackRegion publicEntry path_of_running public_trace)
end Mul

def multiplied (s : State) : State := runDecoded Mul.code s

structure MulEffect (s t : State) : Prop where
  value : BlsPsi2.readCoordinate t.mem (Mul.result s).base =
    Crypto.BlsFp6Mul.product (BlsPsi2.readCoordinate s.mem (Mul.left s).base)
      (BlsPsi2.readCoordinate s.mem (Mul.right s).base)
  ret : t.pc = s.readReg64 .lr
  live : t.status = .Running
  abi : Crypto.ARM64.Imported.ModeledCPUABI s t
  outside : ∀ p, ¬(Mul.result s).Contains p → ¬(Mul.stackRegion s).Contains p → t.mem.cells p = s.mem.cells p

private theorem mul_representation (s t : State)
    (native : Mul.values t.mem (Mul.result s).base =
      Crypto.BlsFp2Mul.reference (Crypto.BlsFp2Mul.ARM64.encoded s.mem (Mul.left s).base)
        (Crypto.BlsFp2Mul.ARM64.encoded s.mem (Mul.right s).base)) :
    BlsPsi2.readCoordinate t.mem (Mul.result s).base =
      Crypto.BlsFp6Mul.product (BlsPsi2.readCoordinate s.mem (Mul.left s).base)
        (BlsPsi2.readCoordinate s.mem (Mul.right s).base) := by
  rw [packed_coefficients,← product_reference,encoded_representation,encoded_representation] at native
  exact native

set_option maxRecDepth 18000 in
theorem mul_effect {base : Address} (c : Mul.Invocation (multiplyAt base)) :
    MulEffect c.cpu (multiplied c.cpu) := by
  have full : Crypto.BlsFp6Mul.ARM64.LeafMul.Result c (multiplied c.cpu) := Mul.full_serial c
  exact ⟨mul_representation _ _ full.answer,full.returns,full.running,full.abi,full.frame⟩

set_option maxRecDepth 18000 in
theorem mul_paired {base : Address} (a b : Mul.Invocation (multiplyAt base))
    (same : PublicRegisters Mul.publicEntry a.cpu b.cpu) :
    ∃ events, events.length = 1179 ∧
      LinkedExecution (imageAt base) a.cpu events (multiplied a.cpu) ∧
      LinkedExecution (imageAt base) b.cpu events (multiplied b.cpu) := by
  obtain ⟨e,leftRun⟩ := Mul.path_of_running a.pc a.codeLoaded (mul_effect a).live
  obtain ⟨f,rightRun⟩ := Mul.path_of_running b.pc b.codeLoaded (mul_effect b).live
  rw [← Mul.public_trace leftRun rightRun same] at rightRun
  exact ⟨e,leftRun.event_count.trans Crypto.BlsFp2Mul.ARM64.exact_decode.2,
    embed_multiply leftRun,embed_multiply rightRun⟩

end Crypto.BlsPsi.ARM64
