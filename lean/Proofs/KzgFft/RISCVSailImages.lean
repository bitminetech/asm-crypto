import Proofs.KzgFrMul.RISCVSail
import Proofs.RISCV64.Generated.SailKzgBitReversalDecode
import Proofs.KzgFft.RISCVValid
import Proofs.RISCV64.Generated.SailKzgFftDecode
import Proofs.RISCV64.Generated.SailKzgFrAddDecode
import Proofs.RISCV64.Generated.SailKzgFrSubDecode

namespace Crypto.Kzg.Fft.RISCV64
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (Op projection embedScalar)
open Crypto.RISCV64.SailPort

set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

private theorem project_core {width : Nat} {ast : LeanRV64D.instruction} {op : Crypto.X25519.Invert.RISCV64.Op}
    (known : Crypto.X25519.Invert.RISCV64.instruction (width, ast) = some op) :
    projection (width, ast) = some (.core op) := by
  unfold projection
  split
  · rename_i count source destination shape
    change ast = .RTYPE (count, source, destination, .SLL) at shape
    rw [shape] at known
    change (none : Option Crypto.X25519.Invert.RISCV64.Op) = some op at known
    contradiction
  · rw [known]
    rfl

private theorem project_poly {width : Nat} {ast : LeanRV64D.instruction} {op : Crypto.Poly1305.RISCV64.Op}
    (known : polyInstruction (width, ast) = some op) :
    projection (width, ast) = some (embedScalar op) := by
  apply project_core
  rw [Crypto.X25519.Invert.RISCV64.instruction, known]

theorem image_decode (entry : Crypto.RISCV64.CPU) (m : Machine) (r : Piece)
    (profile : DecodeProfile m) (i : Nat) (inside : i < ((images entry.pc).bytes r).length) :
    ChunkImageDecodeAt (project r) ((images entry.pc).decoder r) ((images entry.pc).bytes r) m i := by
  cases r with
  | main =>
    apply kzgfftDecodeAtStarts m profile
    have eq := Option.some.inj kzgfftDecodeStartsComplete
    rw [← eq]
    exact List.mem_range.mpr inside
  | reversal =>
    obtain ⟨width,ast,poly,decoded,projected,parsed⟩ := kzgbitreversalDecodeAtStarts m profile i (by
      rw [← Option.some.inj kzgbitreversalDecodeStartsComplete]
      exact List.mem_range.mpr inside)
    exact ⟨width,ast,embedScalar poly,decoded,project_poly projected,
      by simp only [images,parsed,Option.map_some]⟩
  | mul =>
    obtain ⟨width,ast,poly,decoded,projected,parsed⟩ := Crypto.Kzg.FrMul.RISCV64.sail_certificate m i profile inside
    exact ⟨width,ast,embedScalar poly,decoded,project_poly projected,
      by simp only [images,parsed,Option.map_some]⟩
  | add =>
    have atChunk := kzgfraddDecodeAtStarts m profile i (by
      rw [← Option.some.inj kzgfraddDecodeStartsComplete]
      exact List.mem_range.mpr inside)
    obtain ⟨width,ast,op,decoded,projected,parsed⟩ := atChunk
    refine ⟨width,ast,liftCore op,decoded,by simp only [project,Crypto.BlsG2Mul.Standard.RISCV64.caller_of_aes _ _ _ projected,Option.map_some,liftCore],?_⟩
    simp only [images,parsed,Option.map_some]
  | sub =>
    have atChunk := kzgfrsubDecodeAtStarts m profile i (by
      rw [← Option.some.inj kzgfrsubDecodeStartsComplete]
      exact List.mem_range.mpr inside)
    obtain ⟨width,ast,op,decoded,projected,parsed⟩ := atChunk
    refine ⟨width,ast,liftCore op,decoded,by simp only [project,Crypto.BlsG2Mul.Standard.RISCV64.caller_of_aes _ _ _ projected,Option.map_some,liftCore],?_⟩
    simp only [images,parsed,Option.map_some]

theorem image_admissible (entry : Crypto.RISCV64.CPU) (r : Piece) {chunk : Array UInt8} {op : Op}
    (member : chunk ∈ (images entry.pc).bytes r) (parsed : (images entry.pc).decoder r chunk = some op) :
    admissible r op = true := by
  have all := child_valid entry r
  simpa [parsed] using List.all_eq_true.mp all chunk member

end Crypto.Kzg.Fft.RISCV64
