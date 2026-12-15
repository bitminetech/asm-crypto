import Proofs.P256ECDH.X86AffineInvocation

namespace Crypto.P256.ECDH.X86_64

open Crypto.P256.PublicKey (orderWords valid)

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64)
open EthLib.Cryptography.Secp256r1 (Montgomery)
open EthLib.Cryptography.Word64 (rawOfNat_val)

set_option maxRecDepth 23000
set_option maxHeartbeats 3000000

private theorem read_view (m : Mem) (p : Val) : Crypto.P256.ModMul.X86_64.readLimbs m p =
    Crypto.P256.ModAdd.ARM64.readLimbs (byteView m) p := by
  simp only [Crypto.P256.ModMul.X86_64.readLimbs, Crypto.P256.ModAdd.ARM64.readLimbs, byteView_read64]

theorem affine_reference {base : Val} {a : Authority} {s : Cpu} {p : PointMul.Point}
    (c : PointAffine.X86_64.Invocation base a s)
    (raw : PointAdd.X86_64.pointAt s (PointAffine.X86_64.inputBuffer s).base = PointMul.X86_64.residues p) :
    PointAffine.reference c.inputPoint = PointAffine.reference ⟨p.x, p.y, p.z⟩ := by
  let area := (PointAffine.X86_64.inputBuffer s).base
  have x : PointAffine.X86_64.inputValue s 0 = p.x.raw.val := by
    have eq : (Crypto.P256.ModAdd.ARM64.readLimbs (byteView s.mem) area).value = p.x.raw.val := congrArg PointAdd.Point.x raw
    unfold PointAffine.X86_64.inputValue
    rw [read_view]
    change (Crypto.P256.ModAdd.ARM64.readLimbs (byteView s.mem) (area + 0#64)).value = _
    rwa [BitVec.add_zero]
  have y : PointAffine.X86_64.inputValue s 1 = p.y.raw.val := by
    rw [PointAffine.X86_64.inputValue, read_view]
    exact congrArg PointAdd.Point.y raw
  have z : PointAffine.X86_64.inputValue s 2 = p.z.raw.val := by
    rw [PointAffine.X86_64.inputValue, read_view]
    exact congrArg PointAdd.Point.z raw
  have decode (n : Nat) (bound : n < PointAffine.prime) (v : Montgomery) (eq : n = v.raw.val) :
      Montgomery.toFin (PointAffine.ofResidue n bound) = Montgomery.toFin v := by
    apply Fin.ext
    rw [PointAffine.decode_residue, PointAffine.decode_residue]
    change Crypto.P256.ModPow.decodeMont PointAffine.prime (EthLib.Cryptography.Word64.rawOfNat n).val =
      Crypto.P256.ModPow.decodeMont PointAffine.prime v.raw.val
    rw [rawOfNat_val n (bound.trans (by decide +kernel)), eq]
  have x' := decode _ (c.canonical 0) p.x x
  have y' := decode _ (c.canonical 1) p.y y
  have z' := decode _ (c.canonical 2) p.z z
  change ((Montgomery.toFin (PointAffine.ofResidue _ (c.canonical 0)) *
      EthLib.Cryptography.Secp256r1.Fp.inv (Montgomery.toFin (PointAffine.ofResidue _ (c.canonical 2)))).val,
    (Montgomery.toFin (PointAffine.ofResidue _ (c.canonical 1)) *
      EthLib.Cryptography.Secp256r1.Fp.inv (Montgomery.toFin (PointAffine.ofResidue _ (c.canonical 2)))).val) = _
  rw [x', y', z']
  rfl

end Crypto.P256.ECDH.X86_64
