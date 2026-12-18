import Proofs.BlsAggregate.RISCVRestoreWalk
import Proofs.BlsAggregate.RISCVCompressFrame
import Proofs.BlsG2Compress.RISCVAmbientPieces
import Proofs.BlsG2Compress.RISCVToBytesReplay

set_option maxRecDepth 26000
set_option maxHeartbeats 4800000
namespace Crypto.BlsAggregate.RISCV64

open Crypto.Baseline (BorrowScope Region CallAccess)
open Crypto.RISCV64 (CPU Addr Access Memory MemorySchedule BorrowAgreement memoryEvent)
open Crypto.BlsG2Uncompress.RISCV64 (Walk Stable TextImage)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_pc restricted_read8 restricted_read64 restricted_scope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open EthLib.Cryptography.Bls (G1 G2 BLSSignature)

open Crypto.BlsG2Uncompress.RISCV64 (PolyImage sign_image poly_stable)
open Crypto.RISCV64.SailPort
open Crypto.BlsG2Compress.RISCV64 (Callee Context Native bytes_valid bytes_certificate)
open Crypto.Keccak256 (byteLength)

variable {o b s t u : CPU} {i off : Nat} {p q : G2} {k : BLSSignature} {tail : Signatures}
  {e f : List (List Access)} {base : Addr}

theorem inverse_walk {c : BlsFp2Inverse.RISCV64.Invocation base}
    (path : BlsFp2Inverse.RISCV64.Native c s e t) : Walk s e t := by
  induction path with
  | empty => exact .nil _
  | @segment j _ _ _ ctx cert step =>
    exact .scalar ⟨ctx.mapped.encoded j,ctx.mapped.executable j⟩ cert step
  | inverse _ _ step => exact .inverse (.run _ step)
  | append _ _ ih jh => exact .append ih jh

theorem affine_walk {c : BlsG2Affine.RISCV64.Invocation base}
    (path : BlsG2Affine.RISCV64.Native c s e t) : Walk s e t := by
  induction path with
  | nil => exact .nil _
  | @segment j _ _ _ ctx ordinary step =>
    exact .scalar ⟨ctx.mapped.code j,ctx.mapped.exec j⟩ (BlsG2Affine.RISCV64.Image.verified ordinary) step
  | inverse _ _ _ _ step => exact inverse_walk step
  | append _ _ ih jh => exact .append ih jh

theorem sign_walk (path : BlsFp2SignBit.RISCV64.StandardCall.LinkedRun base s e t)
    (images : ∀ i : BlsFp2SignBit.RISCV64.StandardCall.Image, TextImage i.bytes (i.address base) s) :
    Walk s e t := by
  induction path with
  | done => exact .nil _
  | @segment a b out i ops front rest step _ ih =>
    exact .append (.poly (images i) (sign_image i) step)
      (ih (fun j => (images j).advance (poly_stable step)))

private def packedChunk (c : Array UInt8) : Bool :=
  c.size == if ((c[1]!.toBitVec).append (c[0]!.toBitVec)).setWidth 2 = 3#2 then 4 else 2

theorem byte_image (i : BlsFpToBytes.RISCV64.StandardCall.Image) : PolyImage i.bytes := by
  have packed : i.bytes.all packedChunk = true := by
    cases i with
    | wrapper => decide +kernel
    | child j => cases j <;> decide +kernel
  exact ⟨⟨bytes_valid i,bytes_certificate i⟩,fun c hit => beq_iff_eq.mp (List.all_eq_true.mp packed c hit)⟩

theorem compress_walk {c : BlsG2Compress.RISCV64.Invocation base} (path : Native c s e t) :
    Walk s e t := by
  induction path with
  | wrapper ctx step =>
    exact .scalar ⟨ctx.loaded .wrapper,ctx.executable .wrapper⟩ BlsG2Compress.RISCV64.wrapper_sail step
  | affine step => exact affine_walk step
  | @bytes entry p q r s out a b d e f child ctx run =>
    have img (i : BlsFpToBytes.RISCV64.StandardCall.Image) :
        TextImage i.bytes (i.address (Callee.toHigh.base base)) entry :=
      ⟨ctx.loaded (.toBytes i),ctx.executable (.toBytes i)⟩
    have first : Walk entry a p := .poly (img .wrapper) (byte_image .wrapper) run.start
    have second : Walk entry (a ++ b) q := first.append
      (.poly ((img (.child .canonical)).advance first.stable) (byte_image (.child .canonical)) run.before)
    have third : Walk entry (a ++ b ++ d) r := second.append
      (.poly ((img (.child .multiply)).advance second.stable) (byte_image (.child .multiply)) run.product)
    have fourth : Walk entry (a ++ b ++ d ++ e) s := third.append
      (.poly ((img (.child .canonical)).advance third.stable) (byte_image (.child .canonical)) run.after)
    exact fourth.append (.poly ((img .wrapper).advance fourth.stable) (byte_image .wrapper) run.finish)
  | sign ctx step =>
    exact sign_walk step (fun i => ⟨ctx.loaded (.sign i),ctx.executable (.sign i)⟩)
  | append _ _ ih jh => exact .append ih jh

#print axioms inverse_walk
#print axioms affine_walk
#print axioms sign_walk
#print axioms byte_image
#print axioms compress_walk

end Crypto.BlsAggregate.RISCV64
