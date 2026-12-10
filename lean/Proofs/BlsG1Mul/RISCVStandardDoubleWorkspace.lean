import Proofs.BlsG1Mul.RISCVStandardWorkspaceAlignment

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000


structure DoubleCode (s : CPU) : Prop where
  placed : Crypto.BlsG1Double.Standard.RISCV64.Placed s s
  poolValid : ∀ op, (Crypto.BlsG1Double.Standard.RISCV64.poolRegion s op).Valid
  codeValid : ∀ r, (Crypto.BlsG1Double.Standard.RISCV64.extent s r).Valid
  stackPool : ∀ op, (activeStack s).Disjoint (Crypto.BlsG1Double.Standard.RISCV64.poolRegion s op)
  stackCode : ∀ r, (activeStack s).Disjoint (Crypto.BlsG1Double.Standard.RISCV64.extent s r)
  readPool : ∀ op, Crypto.BlsG1Double.Standard.RISCV64.ReadWindow (Crypto.BlsG1Double.Standard.RISCV64.poolRegion s op) s.mem
  modulusMatches : ∀ op, readWords s.mem (Crypto.BlsG1Double.Standard.RISCV64.poolRegion s op).base = modulusWords
  inverseMatches : s.mem.read64 ((Crypto.BlsG1Double.Standard.RISCV64.poolRegion s .mul).base+48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

noncomputable def double_workspace_resources (s : CPU) (rights : WorkspaceRights s)
    (sp : (s.reg 2#5).toNat % 16 = 0) (ra : (s.reg 1#5).toNat % 2 = 0)
    (input : s.reg 10#5 = s.reg 2#5)
    (output : s.reg 11#5 = s.reg 2#5 + 288#64)
    (code : DoubleCode s)
    (canonical : ∀ i, Crypto.BlsG1Double.inputValue (Crypto.BlsG1Double.Standard.RISCV64.layout s) s.mem i < modulus) :
    Crypto.BlsG1Double.Standard.RISCV64.UnscopedResources s.pc := by
  have sh := workspace_shape s rights.valid
  have al := workspace_alignment s sp
  have ws := workspace_windows s rights sp
  have acc : pointRegion (Crypto.BlsG1Double.Standard.RISCV64.layout s).source = accumulator s := by
    change pointRegion (s.reg 10#5) = pointRegion (s.reg 2#5)
    rw [input]
  have tmp : pointRegion (Crypto.BlsG1Double.Standard.RISCV64.layout s).destination = temporary s := by
    change pointRegion (s.reg 11#5) = pointRegion (s.reg 2#5 + 288#64)
    rw [output]
  have stk : Crypto.BlsG1Double.Standard.RISCV64.stackRegion s = doubleStack s := rfl
  refine { cpu := s
           pc := rfl
           placed := code.placed
           sourceValid := ?_
           outputValid := ?_
           stackValid := ?_
           poolValid := code.poolValid
           codeValid := code.codeValid
           stackSource := ?_
           stackOutput := ?_
           stackPool := ?_
           stackCode := ?_
           outPool := ?_
           outCode := ?_
           aliases := ?_
           readSource := ?_
           readStack := ?_
           readPool := code.readPool
           writeStack := ?_
           writeOutput := ?_
           stackAligned := sp
           returnAligned := ra
           sourceAligned := ?_
           outputAligned := ?_
           canonical := canonical
           modulusMatches := code.modulusMatches
           inverseMatches := code.inverseMatches }
  · rw [acc]; exact sh.accValid
  · rw [tmp]; exact sh.temporaryValid
  · rw [stk]; exact sh.doubleValid
  · rw [stk, acc]; exact sh.doubleAcc
  · rw [stk, tmp]; exact sh.doubleTemporary
  · intro op p h; exact code.stackPool op p ⟨double_stack_inside s rights.valid p h.1, h.2⟩
  · intro r p h; exact code.stackCode r p ⟨double_stack_inside s rights.valid p h.1, h.2⟩
  · intro op p h; exact code.stackPool op p ⟨temporary_inside s rights.valid p (tmp ▸ h.1), h.2⟩
  · intro r p h; exact code.stackCode r p ⟨temporary_inside s rights.valid p (tmp ▸ h.1), h.2⟩
  · right; rw [tmp, acc]; intro p h; exact sh.accTemporary p ⟨h.2, h.1⟩
  · rw [acc]; exact ws.accRead
  · rw [stk]; exact ws.doubleRead
  · rw [stk]; exact ws.doubleWrite
  · rw [tmp]; exact ws.temporaryWrite
  · change (s.reg 10#5).toNat % 8 = 0
    rw [input]
    exact al.acc
  · change (s.reg 11#5).toNat % 8 = 0
    rw [output]
    exact al.temporary

#print axioms double_workspace_resources
end Crypto.BlsG1Mul.Standard.RISCV64
