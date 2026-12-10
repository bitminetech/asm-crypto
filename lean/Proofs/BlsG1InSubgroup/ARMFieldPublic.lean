import Proofs.BlsG1InSubgroup.ARMWrapperFieldCall

set_option maxRecDepth 16000

namespace Crypto.BlsG1InSubgroup.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64 (PublicRegisters needsFlags checkPublicFragment replay_public call_observation_public)

private theorem operands_public {base : Word} {s t : State} (arg : Operand)
    (sp : s.sp = t.sp) (src : s.readReg64 .x19 = t.readReg64 .x19) :
    arg.location base s = arg.location base t := by
  cases arg <;> simp [Operand.location,sp,src]

theorem field_transfer_public {base : Word} {s t : State} {step : FieldStep} {site : Nat}
    {headA headB : List InstructionObservation}
    (member : (step, site) ∈ xCalls ++ yCalls)
    (openingA : Crypto.Poly1305.ARM64.Replay (wrapperImageAt base .wrapper) s
      (fieldArgs step site) headA (fieldPrepared step site s))
    (openingB : Crypto.Poly1305.ARM64.Replay (wrapperImageAt base .wrapper) t
      (fieldArgs step site) headB (fieldPrepared step site t))
    (pcS : s.pc = base + BitVec.ofNat 64 (site - 12))
    (pcT : t.pc = base + BitVec.ofNat 64 (site - 12))
    (sp : s.sp = t.sp) (src : s.readReg64 .x19 = t.readReg64 .x19) :
    (headA ++ [instructionObservation (fieldCall step site) (fieldPrepared step site s)]) =
      (headB ++ [instructionObservation (fieldCall step site) (fieldPrepared step site t)]) ∧
    PublicRegisters [0, 1, 2, 30] (fieldEntered step site s) (fieldEntered step site t) := by
  have input : PublicRegisters [19#5] s t := by
    refine ⟨pcS.trans pcT.symm,sp,?_⟩
    intro r h
    simp only [List.mem_singleton] at h
    subst r
    exact src
  have check : checkPublicFragment [19#5] (fieldArgs step site) = true := by
    simp only [xCalls,yCalls,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,
      or_false,Prod.mk.injEq] at member
    rcases member with h | h | h | h | h | h | h | h | h | h <;> obtain ⟨rfl,rfl⟩ := h <;> decide +kernel
  have noFlags : needsFlags (fieldArgs step site) = false := by
    simp only [xCalls, yCalls, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq] at member
    rcases member with h | h | h | h | h | h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := h <;> decide +kernel
  obtain ⟨sameHead,prepared⟩ := replay_public openingA openingB input (by simp [noFlags]) check
  have sameCall : instructionObservation (fieldCall step site) (fieldPrepared step site s) =
      instructionObservation (fieldCall step site) (fieldPrepared step site t) := call_observation_public _ prepared.pc prepared.stack
  have a := enter_field member pcS
  have b := enter_field member pcT
  have child : PublicRegisters [0,1,2,30] (fieldEntered step site s) (fieldEntered step site t) := by
    refine ⟨a.pc.trans b.pc.symm,a.sp.trans (sp.trans b.sp.symm),?_⟩
    intro r h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact a.left.trans ((operands_public step.left sp src).trans b.left.symm)
    · exact a.right.trans ((operands_public step.right sp src).trans b.right.symm)
    · exact a.dst.trans ((congrArg (·+step.result.zeroExtend 64) sp).trans b.dst.symm)
    · exact a.lr.trans b.lr.symm
  exact ⟨by rw [sameHead, sameCall], child⟩

end Crypto.BlsG1InSubgroup.ARM64
