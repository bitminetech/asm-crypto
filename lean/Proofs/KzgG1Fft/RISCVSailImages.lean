import Proofs.KzgG1Fft.RISCVMap
import Proofs.RISCV64.Generated.SailKzgG1FftDecode
import Proofs.RISCV64.Generated.SailKzgBitReversalDecode
import Proofs.RISCV64.Generated.SailKzgFrCanonicalDecode
import Proofs.KzgFrMul.RISCVSail
import Proofs.BlsG1Neg.RISCV64ActualSailDecode
import Proofs.BlsG1Neg.RISCV64ActualFieldDecode
import Proofs.BlsG1Mul.RISCVStandardSailTransfer

namespace Crypto.Kzg.G1Fft.RISCV64
open Crypto.RISCV64.SailPort
open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (Op)
set_option maxRecDepth 28000
set_option maxHeartbeats 17000000

def project : Piece → (Nat × LeanRV64D.instruction) → Option Op
  | .group _ => Crypto.X25519.Invert.RISCV64.callerInstruction
  | _ => Crypto.X25519.Invert.RISCV64.instruction

def admissible : Piece → Op → Bool
  | .group _ => Crypto.BlsG1Mul.Standard.RISCV64.combinedValid
  | _ => Crypto.X25519.Invert.RISCV64.valid

theorem child_valid (s : CPU) (r : Piece) :
    ((images s).bytes r).all
      (fun chunk => ((images s).decoder r chunk).any (admissible r)) = true := by
  cases r with
  | group r => exact Crypto.BlsG1Mul.Standard.RISCV64.child_valid (groupEntry s) r
  | _ => dsimp only [images,admissible] <;> decide +kernel

private theorem project_poly {width : Nat} {ast : LeanRV64D.instruction} {op : Crypto.Poly1305.RISCV64.Op}
    (known : polyInstruction (width, ast) = some op) :
    Crypto.X25519.Invert.RISCV64.instruction (width, ast) = some (embedScalar op) := by
  rw [Crypto.X25519.Invert.RISCV64.instruction,known]
  rfl

theorem image_decode (entry : CPU) (m : Machine) (r : Piece)
    (profile : DecodeProfile m) (i : Nat) (inside : i < ((images entry).bytes r).length) :
    ChunkImageDecodeAt (project r) ((images entry).decoder r) ((images entry).bytes r) m i := by
  cases r with
  | group r => exact Crypto.BlsG1Mul.Standard.RISCV64.image_decode (groupEntry entry) m r profile i inside
  | parent =>
    apply kzgg1fftDecodeAtStarts m profile
    rw [← Option.some.inj kzgg1fftDecodeStartsComplete]
    exact List.mem_range.mpr inside
  | reversal =>
    obtain ⟨width,ast,poly,decoded,projected,parsed⟩ := kzgbitreversalDecodeAtStarts m profile i (by
      rw [← Option.some.inj kzgbitreversalDecodeStartsComplete]
      exact List.mem_range.mpr inside)
    exact ⟨width,ast,embedScalar poly,decoded,project_poly projected,
      by simp only [images,parsed,Option.map_some]⟩
  | scalar =>
    obtain ⟨width,ast,poly,decoded,projected,parsed⟩ := kzgfrcanonicalDecodeAtStarts m profile i (by
      rw [← Option.some.inj kzgfrcanonicalDecodeStartsComplete]
      exact List.mem_range.mpr inside)
    exact ⟨width,ast,embedScalar poly,decoded,project_poly projected,
      by simp only [images,parsed,Option.map_some]⟩
  | field =>
    obtain ⟨width,ast,poly,decoded,projected,parsed⟩ := Crypto.Kzg.FrMul.RISCV64.sail_certificate m i profile inside
    exact ⟨width,ast,embedScalar poly,decoded,project_poly projected,
      by simp only [images,parsed,Option.map_some]⟩
  | negative =>
    obtain ⟨width,ast,poly,decoded,projected,parsed⟩ := actualG1NegDecode m profile i (by
      rw [show actualG1NegStarts = List.range Crypto.BlsG1Neg.RISCV64Actual.image.length by decide +kernel]
      exact List.mem_range.mpr inside)
    exact ⟨width,ast,embedScalar poly,decoded,project_poly projected,
      by simp only [images,parsed,Option.map_some]⟩
  | fp =>
    obtain ⟨width,ast,poly,decoded,projected,parsed⟩ := g1negactualfieldDecodeAtStarts m profile i (by
      rw [← Option.some.inj g1negactualfieldDecodeStartsComplete]
      exact List.mem_range.mpr inside)
    exact ⟨width,ast,embedScalar poly,decoded,project_poly projected,
      by simp only [images,parsed,Option.map_some]⟩

theorem image_admissible (entry : Crypto.RISCV64.CPU) (r : Piece) {chunk : Array UInt8} {op : Op}
    (member : chunk ∈ (images entry).bytes r) (parsed : (images entry).decoder r chunk = some op) :
    admissible r op = true := by
  have all := child_valid entry r
  simpa [parsed] using List.all_eq_true.mp all chunk member


#print axioms image_decode
#print axioms image_admissible
end Crypto.Kzg.G1Fft.RISCV64
