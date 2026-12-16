import Proofs.KzgQuotientInDomain.RISCVValid
import Proofs.RISCV64.Generated.SailKzgQuotientInDomainDecode
import Proofs.RISCV64.Generated.SailKzgFrAddDecode
import Proofs.RISCV64.Generated.SailKzgFrSubDecode

namespace Crypto.Kzg.QuotientInDomain.RISCV64
open Crypto.X25519.Invert.RISCV64 (Op instruction valid)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrPow.RISCV64 (Routine sail_certificate)
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

theorem image_decode (entry : Crypto.RISCV64.CPU) (m : Machine) (r : Piece)
    (profile : DecodeProfile m) (i : Nat) (inside : i < ((images entry.pc).bytes r).length) :
    ChunkImageDecodeAt (project r) ((images entry.pc).decoder r) ((images entry.pc).bytes r) m i := by
  cases r with
  | main =>
    apply kzgquotientindomainDecodeAtStarts m profile
    have eq := Option.some.inj kzgquotientindomainDecodeStartsComplete
    rw [← eq]
    exact List.mem_range.mpr inside
  | child k => exact BatchInverse.RISCV64.image_decode {entry with pc := batch entry.pc} m k profile i inside
  | add =>
    have atChunk := kzgfraddDecodeAtStarts m profile i (by
      rw [← Option.some.inj kzgfraddDecodeStartsComplete]
      exact List.mem_range.mpr inside)
    obtain ⟨width,ast,op,decoded,projected,parsed⟩ := atChunk
    refine ⟨width,ast,Op.core op,decoded,Crypto.BlsG2Mul.Standard.RISCV64.caller_of_aes _ _ _ projected,?_⟩
    simp only [images,parsed,Option.map_some]
  | sub =>
    have atChunk := kzgfrsubDecodeAtStarts m profile i (by
      rw [← Option.some.inj kzgfrsubDecodeStartsComplete]
      exact List.mem_range.mpr inside)
    obtain ⟨width,ast,op,decoded,projected,parsed⟩ := atChunk
    refine ⟨width,ast,Op.core op,decoded,Crypto.BlsG2Mul.Standard.RISCV64.caller_of_aes _ _ _ projected,?_⟩
    simp only [images,parsed,Option.map_some]

theorem image_admissible (entry : Crypto.RISCV64.CPU) (r : Piece) {chunk : Array UInt8} {op : Op}
    (member : chunk ∈ (images entry.pc).bytes r) (parsed : (images entry.pc).decoder r chunk = some op) :
    admissible r op = true := by
  have all := child_valid entry r
  simpa [parsed] using List.all_eq_true.mp all chunk member

end Crypto.Kzg.QuotientInDomain.RISCV64
