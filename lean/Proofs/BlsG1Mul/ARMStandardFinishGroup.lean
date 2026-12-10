import Proofs.BlsG1Mul.ARMStandardFinishReady
import Proofs.BlsG1Mul.ARMStandardCanonical
import Proofs.BlsG1Mul.ARMStandardAlignedLink
import Proofs.BlsG1Mul.Representation

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.BlsG1Double (coordinates pointValue)
open Crypto.BlsFp2Mul (fieldValue)
open Crypto.BlsFpNeg (modulus)
open EthLib.Cryptography.Bls (Fp G1)

theorem child_finish_inputs {base : Word} {s t : State} {p q : G1 Fp}
    (entry : Prepared .finish base s t) (left : pointValue s.mem s.sp = coordinates p)
    (right : pointValue s.mem (s.sp+144#64) = coordinates q) :
    ∀ second i, BlsG1Add.inputValue (BlsG1Add.ARM64.layout t) t.mem second i < modulus := by
  intro second i
  cases second
  · change fieldValue t.mem (t.readReg64 .x0+BitVec.ofNat 64 (48 * (i.val : Nat))) < modulus
    have first := entry.first
    simp (config := {decide := true}) only [ite_false, BitVec.add_zero] at first
    rw [first,entry.memory]; exact canonical_point_value left i
  · have src : t.readReg64 .x1 = s.sp+144#64 := entry.second
    change fieldValue t.mem (t.readReg64 .x1+BitVec.ofNat 64 (48 * (i.val : Nat))) < modulus
    rw [src,entry.memory]; exact canonical_point_value right i

theorem finish_group {base : Word} {s : State} {p q : G1 Fp}
    (pc : s.pc = base+404#64) (loaded : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (addCode : AddCode base s) (work : Workspace s)
    (output : FinishOutput base (Child.finish.entered s))
    (left : pointValue s.mem s.sp = coordinates p)
    (right : pointValue s.mem (s.sp+144#64) = coordinates q) :
    ∃ out events, LinkedExecution base s events out ∧
      pointValue out.mem (s.readReg64 .x19) = coordinates (p.add q) ∧
      Crypto.BlsG1Double.ARM64.ReturnFacts (Child.finish.entered s) out ∧
      ∀ a, ¬(addScope base (Child.finish.entered s)).exclusive a → out.mem.cells a = s.mem.cells a := by
  have prep := Child.prepared .finish pc
  obtain ⟨out, events, path, value, returned, frame⟩ := finish_ready pc loaded live
    (add_code_same prep.stack prep.memory addCode) (work_same prep.stack prep.memory work)
    (aligned_child_link .finish loaded prep) output (child_finish_inputs prep left right)
  refine ⟨out,events,path,?_,returned,frame⟩
  simpa only [Crypto.BlsG1Add.reference, (Crypto.BlsG1Mul.decoded_point left).2,
    (Crypto.BlsG1Mul.decoded_point right).2] using value

#print axioms finish_group
end Crypto.BlsG1Mul.ARM64.Standard
