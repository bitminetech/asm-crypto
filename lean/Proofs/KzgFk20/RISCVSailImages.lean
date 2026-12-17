import Proofs.KzgFk20.RISCVPlatform
import Proofs.KzgFk20.Decode
import Proofs.X25519Invert.RISCV64SailRetire
namespace Crypto.Kzg.Fk20.RISCV64
open Crypto.X25519.Invert.RISCV64 (Op valid)
open Crypto.RISCV64 (CPU)
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000


def admissible (_ : Unit) := valid
def project (_ : Unit) := Crypto.X25519.Invert.RISCV64.instruction

theorem child_valid (s : CPU) (r : Unit) :
    ((imagesAt s.pc).bytes r).all
      (fun chunk => ((imagesAt s.pc).decoder r chunk).any (admissible r)) = true := by
  dsimp only [imagesAt,referenceImages,admissible]
  decide +kernel

open Crypto.X25519.Invert.RISCV64 (Op instruction valid)
open Crypto.RISCV64.SailPort
theorem image_decode (entry : Crypto.RISCV64.CPU) (m : Machine) (r : Unit)
    (profile : DecodeProfile m) (i : Nat) (inside : i < ((imagesAt entry.pc).bytes r).length) :
    ChunkImageDecodeAt (project r) ((imagesAt entry.pc).decoder r) ((imagesAt entry.pc).bytes r) m i := by
  apply kzgfk20DecodeAtStarts m profile
  rw [← Option.some.inj kzgfk20DecodeStartsComplete]
  exact List.mem_range.mpr inside

theorem image_admissible (entry : Crypto.RISCV64.CPU) (r : Unit) {chunk : Array UInt8} {op : Op}
    (member : chunk ∈ (imagesAt entry.pc).bytes r) (parsed : (imagesAt entry.pc).decoder r chunk = some op) :
    admissible r op = true := by
  have all := child_valid entry r
  simpa [parsed] using List.all_eq_true.mp all chunk member

end Crypto.Kzg.Fk20.RISCV64
