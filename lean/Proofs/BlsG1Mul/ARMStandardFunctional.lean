import Proofs.BlsG1Mul.ARMStandardEntryCode
import Proofs.BlsG1Mul.Infinity

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsG1Double (pointRegion pointValue coordinates readPoint decode)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open EthLib.Cryptography.Bls (Fp G1)

def inputPoint (s : State) : G1 Fp := decode (readPoint s.mem (s.readReg64 .x0))
def scalarValue (s : State) : Nat := (readLimbs s.mem (s.readReg64 .x1)).value

theorem functional {base : Word} {s : State} (pc : s.pc = base)
    (loaded : (program base).CodeLoaded s.mem) (live : s.status = .Running)
    (aligned : s.spAligned = true) (mem : EntryMemory base s) (code : EntryCode base s)
    (canonical : BlsG1Neg.Valid (readPoint s.mem (s.readReg64 .x0)))
    (curve : BlsG1Double.onCurve (inputPoint s)) :
    ∃ out events, LinkedExecution base s events out ∧
      pointValue out.mem (s.readReg64 .x2) = coordinates (Crypto.BlsG1Mul.reference (scalarValue s) (inputPoint s)) ∧
      G1.projectiveEq (decode (readPoint out.mem (s.readReg64 .x2))) (G1.mulNat (inputPoint s) (scalarValue s)) = true ∧
      Crypto.BlsG1Double.ARM64.ReturnFacts s out ∧ out.readReg64 .x0 = 0#64 ∧
      ∀ a, ¬(outerStack s).Contains a → ¬(entryOutput s).Contains a → out.mem.cells a = s.mem.cells a := by
  have savedValid := saved_valid s mem.stackValid
  have writable (i : _root_.Fin 12) : s.mem.canWrite (s.sp-96#64+BitVec.ofNat 64 (8*(i.val : Nat))) 8 = true := by
    apply caller_region_write _ (callerSaved s) savedValid
    · intro a hit; exact mem.stackWrite a (saved_inside s mem.stackValid a hit)
    · change 8*(i.val : Nat)+8 ≤ 96; have := i.isLt; omega
  have frameAligned : (s.sp-96#64) &&& 15#64 = 0#64 :=
    BlsG1Double.ARM64.aligned_sub _ _ (beq_iff_eq.mp aligned) (by decide)
  have cap := capture_effect s aligned frameAligned writable
  have path := capture_replay pc loaded live aligned frameAligned writable
  obtain ⟨work,res,output⟩ := entry_workspace mem aligned cap path
  obtain ⟨doubleCode,addCode⟩ := entry_code mem code cap path
  have original : pointValue s.mem (s.readReg64 .x0) = coordinates (inputPoint s) :=
    (BlsG1Double.point_value s.mem (s.readReg64 .x0)).trans
      (BlsG1Double.decode_coordinates _ canonical).symm
  have capturedPoint := capture_input mem cap original
  have capturedScalar : (readLimbs (captured s).mem ((captured s).readReg64 .x22)).value = scalarValue s := by
    rw [capture_scalar mem cap]; rfl
  obtain ⟨out,events,execution,value,returned,status,frame⟩ :=
    callable_from_capture_resources pc loaded live aligned mem.stackValid mem.stackRead mem.outputAway
      frameAligned writable work doubleCode addCode res output capturedPoint capturedScalar
  have bound : scalarValue s < 2^256 := (readLimbs s.mem (s.readReg64 .x1)).value_lt
  have projective := Crypto.BlsG1Mul.reference_projective_all (scalarValue s) (inputPoint s) bound curve
  have decoded := (Crypto.BlsG1Mul.decoded_point value).2
  refine ⟨out,events,execution,value,?_,returned,status,frame⟩
  rw [decoded]; exact projective

#print axioms functional
end Crypto.BlsG1Mul.ARM64.Standard
