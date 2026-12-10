import Proofs.BlsG1Mul.RISCVStandardWorkspaceAlignment

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsG1Add (source inputValue)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsG1Add.Standard.RISCV64

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

structure AddCode (s : CPU) : Prop where
  placed : Placed s s
  poolValid : ∀ op, (poolRegion s op).Valid
  oneValid : (oneRegion s).Valid
  codeValid : ∀ r, (extent s r).Valid
  stackPool : ∀ op, (activeStack s).Disjoint (poolRegion s op)
  stackOne : (activeStack s).Disjoint (oneRegion s)
  stackCode : ∀ r, (activeStack s).Disjoint (extent s r)
  readPool : ∀ op, ReadWindow (poolRegion s op) s.mem
  readOne : ReadWindow (oneRegion s) s.mem
  oneMatches : (readWords s.mem (oneRegion s).base).value = 2^384 % modulus
  modulusMatches : ∀ op, readWords s.mem (poolRegion s op).base = modulusWords
  inverseMatches : s.mem.read64 ((poolRegion s .mul).base+48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

noncomputable def add_workspace_resources (s : CPU) (rights : WorkspaceRights s)
    (sp : (s.reg 2#5).toNat % 16 = 0) (ra : (s.reg 1#5).toNat % 2 = 0)
    (first : s.reg 10#5 = s.reg 2#5 + 288#64)
    (second : s.reg 11#5 = s.reg 2#5 + 144#64)
    (output : s.reg 12#5 = s.reg 2#5)
    (code : AddCode s)
    (canonical : ∀ side i, inputValue (layout s) s.mem side i < modulus) :
    UnscopedResources s.pc := by
  have sh := workspace_shape s rights.valid
  have al := workspace_alignment s sp
  have ws := workspace_windows s rights sp
  have fst : pointRegion (source (layout s) false) = temporary s := by
    change pointRegion (s.reg 10#5) = pointRegion (s.reg 2#5 + 288#64)
    rw [first]
  have snd : pointRegion (source (layout s) true) = addend s := by
    change pointRegion (s.reg 11#5) = pointRegion (s.reg 2#5 + 144#64)
    rw [second]
  have dst : pointRegion (layout s).destination = accumulator s := by
    change pointRegion (s.reg 12#5) = pointRegion (s.reg 2#5)
    rw [output]
  have stk : stackRegion s = addStack s := rfl
  refine { cpu := s
           pc := rfl
           placed := code.placed
           sourceValid := ?_
           outputValid := ?_
           stackValid := ?_
           poolValid := code.poolValid
           oneValid := code.oneValid
           codeValid := code.codeValid
           stackSource := ?_
           stackOutput := ?_
           stackPool := ?_
           stackOne := ?_
           stackCode := ?_
           outPool := ?_
           outOne := ?_
           outCode := ?_
           aliases := ?_
           readSource := ?_
           readStack := ?_
           readPool := code.readPool
           readOne := code.readOne
           writeStack := ?_
           writeOutput := ?_
           stackAligned := sp
           returnAligned := ra
           sourceAligned := ?_
           outputAligned := ?_
           canonical := canonical
           oneMatches := code.oneMatches
           modulusMatches := code.modulusMatches
           inverseMatches := code.inverseMatches }
  · intro side; cases side
    · rw [fst]; exact sh.temporaryValid
    · rw [snd]; exact sh.addendValid
  · rw [dst]; exact sh.accValid
  · rw [stk]; exact sh.addValid
  · intro side; cases side
    · rw [stk, fst]; exact sh.addTemporary
    · rw [stk, snd]; exact sh.addAddend
  · rw [stk, dst]; exact sh.addAcc
  · intro op p h; exact code.stackPool op p ⟨add_stack_inside s rights.valid p h.1, h.2⟩
  · intro p h; exact code.stackOne p ⟨add_stack_inside s rights.valid p h.1, h.2⟩
  · intro r p h; exact code.stackCode r p ⟨add_stack_inside s rights.valid p h.1, h.2⟩
  · intro op p h; exact code.stackPool op p ⟨acc_inside s rights.valid p (dst ▸ h.1), h.2⟩
  · intro p h; exact code.stackOne p ⟨acc_inside s rights.valid p (dst ▸ h.1), h.2⟩
  · intro r p h; exact code.stackCode r p ⟨acc_inside s rights.valid p (dst ▸ h.1), h.2⟩
  · intro side; right; cases side
    · rw [dst, fst]; exact sh.accTemporary
    · rw [dst, snd]; exact sh.accAddend
  · intro side; cases side
    · rw [fst]; exact ws.temporaryRead
    · rw [snd]; exact ws.addendRead
  · rw [stk]; exact ws.addRead
  · rw [stk]; exact ws.addWrite
  · rw [dst]; exact ws.accWrite
  · intro side; cases side
    · change (s.reg 10#5).toNat % 8 = 0
      rw [first]; exact al.temporary
    · change (s.reg 11#5).toNat % 8 = 0
      rw [second]; exact al.addend
  · change (s.reg 12#5).toNat % 8 = 0
    rw [output]; exact al.acc

#print axioms add_workspace_resources
end Crypto.BlsG1Mul.Standard.RISCV64
