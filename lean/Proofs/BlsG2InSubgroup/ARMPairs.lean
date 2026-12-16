import Proofs.BlsG2InSubgroup.ARMPsi
import Proofs.BlsG2InSubgroup.ARMSigned
import Proofs.BlsG2InSubgroup.ARMNeg
import Proofs.BlsG2InSubgroup.ARMArithmetic

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5500000

namespace Crypto.BlsG2InSubgroup.ARM64
open Arm64 (Instr State Reg)
open Crypto.BlsG2InSubgroupImage
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305 (Word)

open Crypto.BlsG2MulNegX.ARM64 (platform_of_reg)

def bound : Callee → Nat
  | .signed => BlsG2MulNegX.ARM64.stepsBound
  | .psi => BlsPsi.ARM64.instructionBound
  | .double => BlsG2Double.ARM64.stepsBound
  | .psi2 => BlsPsi2.ARM64.instructionBound
  | .neg => 107
  | .add => BlsG2Add.ARM64.stepsBound

theorem Returned.of_mul {s t : State} (r : BlsG2Mul.ARM64.Resumed s t) : Returned s t :=
  ⟨r.returned,r.stack,r.live,r.platform,r.point,r.index,r.scalar,r.result⟩

theorem Returned.of_signed {s t : State} (r : BlsG2MulNegX.ARM64.Resumed s t) : Returned s t :=
  ⟨r.caller.returns,r.caller.stack,r.caller.live,platform_of_reg r.platform,
    r.caller.saved 3,r.caller.saved 4,r.caller.saved 5,r.caller.saved 2⟩

theorem signed_pair {base : Word} (a b : BlsG2MulNegX.ARM64.Resources (target base .signed))
    (same : Public .signed a.cpu b.cpu) :
    ∃ l r e, e.length ≤ bound .signed ∧
      Outcome base .signed a.cpu l e ∧ Outcome base .signed b.cpu r e := by
  obtain ⟨l,e,lp,le,lr,lv,lm,lf⟩ := signed_path (base := base) a
  obtain ⟨r,f,rp,re,rr,rv,rm,rf⟩ := signed_path (base := base) b
  have eq := signed_public le re ⟨same.stack,same.x,same.y (by decide),same.z (.inl rfl),same.link⟩
  subst f
  refine ⟨l,r,e,signed_count le,
    ⟨lp,.of_signed lr,⟨lv,lm⟩,?_⟩,
    ⟨rp,.of_signed rr,⟨rv,rm⟩,?_⟩⟩
  · intro addr space result
    apply lf
    rintro ⟨i,h⟩
    cases i with
    | stack => exact space h
    | pos => exact result (.inl h)
    | neg => exact result (.inr h)
  · intro addr space result
    apply rf
    rintro ⟨i,h⟩
    cases i with
    | stack => exact space h
    | pos => exact result (.inl h)
    | neg => exact result (.inr h)

#print axioms signed_pair

theorem double_pair {base : Word} (a b : BlsG2Double.ARM64.Resources (target base .double))
    (aligned : (target base .double).toNat % 4 = 0) (same : Public .double a.cpu b.cpu) :
    ∃ l r e, e.length ≤ bound .double ∧
      Outcome base .double a.cpu l e ∧ Outcome base .double b.cpu r e := by
  obtain ⟨l,e,lp,le,lr,lv,lf⟩ := double_path (base := base) a aligned
  obtain ⟨r,f,rp,re,rr,rv,rf⟩ := double_path (base := base) b aligned
  have eq := double_public le re ⟨same.y (by decide),same.x,same.stack,same.link⟩
  subst f
  refine ⟨l,r,e,(double_count le).le,
    ⟨lp,.of_mul lr,lv,?_⟩,
    ⟨rp,.of_mul rr,rv,?_⟩⟩
  · intro addr space result
    apply lf
    exact fun h => h.elim result space
  · intro addr space result
    apply rf
    exact fun h => h.elim result space

#print axioms double_pair

theorem add_pair {base : Word} (a b : BlsG2Add.ARM64.Resources (target base .add))
    (aligned : (target base .add).toNat % 4 = 0) (same : Public .add a.cpu b.cpu) :
    ∃ l r e, e.length ≤ bound .add ∧
      Outcome base .add a.cpu l e ∧ Outcome base .add b.cpu r e := by
  obtain ⟨l,e,lp,le,lr,lv,lf⟩ := add_path (base := base) a aligned
  obtain ⟨r,f,rp,re,rr,rv,rf⟩ := add_path (base := base) b aligned
  have eq := add_public le re ⟨same.x,same.y (by decide),same.z (.inr rfl),same.stack,same.link⟩
  subst f
  refine ⟨l,r,e,(add_count le).le,
    ⟨lp,.of_mul lr,lv,?_⟩,
    ⟨rp,.of_mul rr,rv,?_⟩⟩
  · intro addr space result
    apply lf
    exact fun h => h.elim result space
  · intro addr space result
    apply rf
    exact fun h => h.elim result space

#print axioms add_pair

theorem neg_pair {base : Word} (a b : BlsG2Neg.ARM64.AmbientInvocation (target base .neg))
    (same : Public .neg a.cpu b.cpu) :
    ∃ l r e, e.length ≤ bound .neg ∧
      Outcome base .neg a.cpu l e ∧ Outcome base .neg b.cpu r e := by
  obtain ⟨l,e,lp,le,lr,lv,lf⟩ := neg_path (base := base) a
  obtain ⟨r,f,rp,re,rr,rv,rf⟩ := neg_path (base := base) b
  have eq := neg_public le re ⟨same.stack,same.x,same.y (by decide),same.link⟩
  subst f
  refine ⟨l,r,e,neg_count le,
    ⟨lp,.of_signed lr,lv,?_⟩,
    ⟨rp,.of_signed rr,rv,?_⟩⟩
  · intro addr space result
    apply lf
    exact fun h => h.elim result space
  · intro addr space result
    apply rf
    exact fun h => h.elim result space

#print axioms neg_pair

end Crypto.BlsG2InSubgroup.ARM64
