import Proofs.BlsG2InSubgroup.ARMOutcome
import Proofs.BlsPsi.ARMComplete
import Proofs.BlsPsi2.ARMFinish

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5500000

namespace Crypto.BlsG2InSubgroup.ARM64
open Arm64 (Instr State Reg)
open Crypto.BlsG2InSubgroupImage
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305 (Word)

open Crypto.ARM64.Imported (ModeledCPUABI nonvolatile)

theorem returned_of_abi {s t : State} (h : ModeledCPUABI s t)
    (pc : t.pc = s.readReg64 .lr) (live : t.status = .Running) : Returned s t := by
  refine ⟨pc,h.stack,live,⟨?_,h.vectors,h.fpsr,h.threadPointer⟩,
    congrFun h.nonvolatile 2,congrFun h.nonvolatile 3,congrFun h.nonvolatile 4,congrFun h.nonvolatile 1⟩
  intro r hr
  have eq : r.toNat = 18 := beq_iff_eq.mp hr
  have index : r = 18#5 := BitVec.eq_of_toNat_eq eq
  subst r
  exact congrFun h.nonvolatile 0

theorem psi_pair {base : Word} (a b : BlsPsi.ARM64.Invocation (target base .psi))
    (same : Public .psi a.cpu b.cpu) :
    ∃ l r e, e.length ≤ BlsPsi.ARM64.instructionBound ∧
      Outcome base .psi a.cpu l e ∧ Outcome base .psi b.cpu r e := by
  obtain ⟨l,r,e,lim,lpath,lv,rpath,rv⟩ :=
    BlsPsi.ARM64.complete_paired a b ⟨same.pc,same.stack,same.x,same.y (by decide),same.link⟩
  exact ⟨l,r,e,lim,
    ⟨lift_psi lpath,returned_of_abi lv.abi lv.returns lv.live,lv.value,lv.outside⟩,
    ⟨lift_psi rpath,returned_of_abi rv.abi rv.returns rv.live,rv.value,rv.outside⟩⟩

#print axioms psi_pair

theorem psi2_pair {base : Word} (a b : BlsPsi2.ARM64.Invocation (target base .psi2))
    (same : Public .psi2 a.cpu b.cpu) :
    ∃ l r e, e.length ≤ BlsPsi2.ARM64.instructionBound ∧
      Outcome base .psi2 a.cpu l e ∧ Outcome base .psi2 b.cpu r e := by
  obtain ⟨l,r,e,lim,lpath,lv,rpath,rv⟩ :=
    BlsPsi2.ARM64.complete_paired a b ⟨same.pc,same.stack,same.x,same.link⟩
  exact ⟨l,r,e,lim,
    ⟨lift_psi2 lpath,returned_of_abi lv.abi lv.pc lv.live,lv.point,lv.outside⟩,
    ⟨lift_psi2 rpath,returned_of_abi rv.abi rv.pc rv.live,rv.point,rv.outside⟩⟩

#print axioms psi2_pair

end Crypto.BlsG2InSubgroup.ARM64
