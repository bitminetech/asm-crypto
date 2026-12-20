import Proofs.KzgVerifyKzgProof.Point
import Proofs.KzgVerifyImpl.Operands
import Proofs.KzgTrustedSetupOfBytes.Answer
import Proofs.BlsG2Uncompress.Curve

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyKzgProof

open EthLib.Cryptography.Kzg (TrustedSetup validateKzgG1Point uncompressG1 bytesToBlsField)
open EthLib.Cryptography.Bls (Fp G1 G2 Fr)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.Poly1305 (Word)
open Crypto.Kzg.FrSub (ScalarBytes)
open Crypto.Kzg.TrustedSetupOfBytes (Settings)
open Crypto.BlsG2Uncompress (field_value coordinate_value)

variable {m : Arm64.Memory} {a : Word}

theorem point_value {p : G1 Fp} (h : BlsG1Double.readPoint m a = BlsG1Uncompress.encodePoint p) :
    VerifyImpl.Holds m a p := by
  unfold VerifyImpl.Holds
  rw [BlsG1Double.point_value,h]
  simp only [BlsG1Uncompress.encodePoint,field_value,BlsG1Double.coordinates]

theorem setup_value {p : G2} (h : BlsG2Double.readPoint m a = BlsG2Uncompress.encodePoint p) :
    BlsG2Mul.Holds m a p := by
  unfold BlsG2Mul.Holds
  rw [BlsG2Double.point_value,h]
  simp only [BlsG2Uncompress.encodePoint,coordinate_value,BlsG2Double.coordinates]

theorem point_curve {b : FieldElement} {p : G1 Fp} (h : validateKzgG1Point b = .ok p) :
    BlsG1Double.onCurve p := by
  have u := (validation _).2 _ h
  unfold uncompressG1 at u
  cases ok : G1.uncompress b with
  | error e => rw [ok] at u;cases u
  | ok q =>
    rw [ok] at u
    cases u
    exact BlsG1Decode.uncompress_onCurve ok

def setupPoint (s : TrustedSetup) : G2 := s.g2Monomial[1]'(by decide)
def setupAddress (a : Word) := a + 1179936#64

theorem second (p : TrustedSetupOfBytes.Points) :
    setupPoint p.setup = p.second ⟨1,by decide⟩ := by
  simp [setupPoint,TrustedSetupOfBytes.Points.setup,TrustedSetupOfBytes.pack]

theorem setup_curve {raw : TrustedSetupOfBytes.Input} {s : TrustedSetup}
    (h : TrustedSetupOfBytes.reference raw = .ok s) : BlsG2Double.onCurve (setupPoint s) := by
  obtain ⟨p,d,rfl⟩ := TrustedSetupOfBytes.success_decoded h
  rw [second]
  exact BlsG2Uncompress.uncompress_onCurve (d.second _)

theorem setup_loaded {s : TrustedSetup} (h : Settings a m s) :
    BlsG2Mul.Holds m (setupAddress a) (setupPoint s) := by
  obtain ⟨p,rfl,_,_,g⟩ := h
  rw [second]
  exact setup_value (g ⟨1,by decide⟩)

#print axioms point_value
#print axioms setup_value
#print axioms point_curve
#print axioms second
#print axioms setup_curve
#print axioms setup_loaded

end Crypto.Kzg.VerifyKzgProof
