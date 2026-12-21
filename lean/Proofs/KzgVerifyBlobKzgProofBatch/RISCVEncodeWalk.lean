import Proofs.BlsG2Uncompress.RISCVWalk
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVEncodeSerial

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4500000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.EncodeArgs
open Crypto.Baseline (Address BorrowScope Region Authority)
open Crypto.Kzg.FrToBytes.RISCV64

open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Transcript (Converted)
open Crypto.RISCV64 (CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort


variable {parent : BorrowScope} {base : Address} {l : BlobRow} {p : Placement} {y : Bool}
    {s t : CPU}

open Crypto.BlsG2Uncompress.RISCV64 (Walk TextImage PolyImage)
open private Image.valid Image.certificate from Proofs.KzgFrToBytes.RISCVSchedule

private def packedInstruction (c : Array UInt8) : Bool :=
  c.size == if ((c[1]!.toBitVec).append (c[0]!.toBitVec)).setWidth 2 = 3#2 then 4 else 2

theorem verified (r : Image) : PolyImage r.bytes := by
  have ok : r.bytes.all packedInstruction = true := by
    cases r with
    | wrapper => decide +kernel
    | child q => cases q <;> decide +kernel
  exact ⟨⟨Image.valid r,Image.certificate r⟩, fun c hit => beq_iff_eq.mp (List.all_eq_true.mp ok c hit)⟩

theorem Serial.walk {c : Invocation base} {body : List (List Access)}
    (h : Serial parent c body t) : Walk c.cpu body t := by
  obtain ⟨a,b,d,e,f,path,rfl⟩ := h.fixed
  rw [h.finalState]
  have text (i : Image) : TextImage i.bytes (i.address base) c.cpu :=
    ⟨c.images i,c.executable i⟩
  have head := Walk.poly (text .wrapper) (verified .wrapper) path.start
  have first := head.append (.poly ((text (.child .canonical)).advance head.stable)
    (verified (.child .canonical)) path.child.wrapper)
  have mul := first.append (.poly ((text (.child .multiply)).advance first.stable)
    (verified (.child .multiply)) path.child.inner)
  have last := mul.append (.poly ((text (.child .canonical)).advance mul.stable)
    (verified (.child .canonical)) path.child.tail)
  exact last.append (.poly ((text .wrapper).advance last.stable) (verified .wrapper) path.exit)

#print axioms verified
#print axioms Serial.walk
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.EncodeArgs
