import Proofs.BlsHashToG2.RISCVSerial
import Proofs.BlsHashToG2Point.RISCVSchedule
import Proofs.BlsG2Compress.RISCVToBytesReplay

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2.RISCV64.Stages

open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (Address BorrowScope CallAccess)
open Crypto.BlsClearCofactor.RISCV64 (Included Permits Trace Ambient)
open Crypto.BlsG2Uncompress.RISCV64 (Walk TextImage linked_stable)
variable {s t u a b entry : CPU} {sc small : BorrowScope} {base top : Addr}
  {e f : Trace} {tick : Nat} {m n : Machine} {ctx : Ambient sc}

theorem wrapper_walk (run : Replay base s e t) (image : TextImage riscvInstructions base s) :
    Walk s e t := by
  refine .scalar (base := base) image wrapper_sail ?_
  clear image
  induction run with
  | nil => exact .nil _
  | @step a b op tail fetch grant _ ih => exact .step (op := op) fetch grant ih


open Crypto.BlsG2Uncompress.RISCV64 (PolyImage PolyCertificate)
open Crypto.BlsG2Compress.RISCV64 (bytes_valid bytes_certificate)
open Crypto.BlsFpToBytes.RISCV64.StandardCall.HashCaller (Ready Run)
local notation "ByteImage" => Crypto.BlsFpToBytes.RISCV64.StandardCall.Image
variable {l : Layout} {bytes : List (Array UInt8)}

private def packedChunk (c : Array UInt8) : Bool :=
  c.size == if ((c[1]!.toBitVec).append (c[0]!.toBitVec)).setWidth 2 = 3#2 then 4 else 2

private theorem poly_image (h : PolyCertificate bytes) (packed : bytes.all packedChunk = true) :
    PolyImage bytes := ⟨h, fun c hit => beq_iff_eq.mp (List.all_eq_true.mp packed c hit)⟩

set_option maxHeartbeats 4000000 in
theorem encoder_image (i : ByteImage) : PolyImage i.bytes := by
  refine poly_image ⟨bytes_valid i,bytes_certificate i⟩ ?_
  cases i with
  | wrapper => decide +kernel
  | child j => cases j <;> decide +kernel

theorem encoder_walk {i : Fin 4} {h : Ready l top base i s} (r : Run h e t) :
    Walk s e t := by
  obtain ⟨_,_,_,_,_,_,_,_,_,rfl,z⟩ := r.path
  have all (j : ByteImage) : TextImage j.bytes (j.address base) s :=
    TextImage.widen (sc := BlsFpToBytes.RISCV64.StandardCall.scope base s)
      ⟨h.install.images j,h.install.executable j⟩
  have a := Walk.poly (all .wrapper) (encoder_image .wrapper) z.start
  have b := Walk.poly ((all (.child .canonical)).advance a.stable) (encoder_image (.child .canonical)) z.before
  have c := a.append b
  have d := Walk.poly ((all (.child .multiply)).advance c.stable) (encoder_image (.child .multiply)) z.product
  have f := c.append d
  have g := Walk.poly ((all (.child .canonical)).advance f.stable) (encoder_image (.child .canonical)) z.after
  have j := f.append g
  exact j.append (.poly ((all .wrapper).advance j.stable) (encoder_image .wrapper) z.finish)

theorem FieldHop.walk {i : Fin 4} (p : FieldHop l base i s e t)
    (code : TextImage riscvInstructions base s) : Walk s e t := by
  cases p with
  | run front r => exact (wrapper_walk front code).append (encoder_walk r)

theorem Publish.walk (p : Publish l base s e t)
    (code : TextImage riscvInstructions base s) : Walk s e t := by
  cases p with
  | run x y z w ret =>
    have a := x.walk code
    have b := a.append (y.walk (code.advance a.stable))
    have d := b.append (z.walk (code.advance b.stable))
    have f := d.append (w.walk (code.advance d.stable))
    exact f.append (wrapper_walk ret (code.advance f.stable))

#print axioms wrapper_walk
#print axioms encoder_image
#print axioms encoder_walk
#print axioms FieldHop.walk
#print axioms Publish.walk

end Crypto.BlsHashToG2.RISCV64.Stages
