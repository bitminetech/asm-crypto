import Proofs.BlsG1Mul.RISCVStandardLiteralResources
import Proofs.BlsG1Mul.RISCVStandardAddResources
import Proofs.BlsG1Mul.RISCVStandardAddWorkspace

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsG1Add (source inputValue)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsG1Add.Standard.RISCV64

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

structure FinalOutputResources (s : CPU) : Prop where
  valid : (pointRegion (s.reg 9#5)).Valid
  aligned : (s.reg 9#5).toNat % 8 = 0
  writable : WriteWindow (pointRegion (s.reg 9#5)) s.mem
  stackAway : (activeStack s).Disjoint (pointRegion (s.reg 9#5))
  literalAway : (pointRegion (s.reg 9#5)).Disjoint (literalRegion s)
  poolAway : ∀ op, (pointRegion (s.reg 9#5)).Disjoint (poolRegion s op)
  oneAway : (pointRegion (s.reg 9#5)).Disjoint (oneRegion s)
  codeAway : ∀ r, (pointRegion (s.reg 9#5)).Disjoint (extent s r)

noncomputable def final_resources (s : CPU) (rights : WorkspaceRights s)
    (sp : (s.reg 2#5).toNat % 16 = 0) (ra : (s.reg 1#5).toNat % 2 = 0)
    (first : s.reg 10#5 = s.reg 2#5)
    (second : s.reg 11#5 = s.reg 21#5)
    (output : s.reg 12#5 = s.reg 9#5)
    (code : AddCode s) (lit : LiteralResources s) (dstRes : FinalOutputResources s)
    (canonical : ∀ side i, inputValue (layout s) s.mem side i < modulus) :
    UnscopedResources s.pc := by
  have sh := workspace_shape s rights.valid
  have al := workspace_alignment s sp
  have ws := workspace_windows s rights sp
  have fst : pointRegion (source (layout s) false) = accumulator s := by
    change pointRegion (s.reg 10#5) = pointRegion (s.reg 2#5)
    rw [first]
  have snd : pointRegion (source (layout s) true) = literalRegion s := by
    change pointRegion (s.reg 11#5) = pointRegion (s.reg 21#5)
    rw [second]
  have dst : pointRegion (layout s).destination = pointRegion (s.reg 9#5) := by
    change pointRegion (s.reg 12#5) = pointRegion (s.reg 9#5)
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
    · rw [fst]; exact sh.accValid
    · rw [snd]; exact lit.readable.valid
  · rw [dst]; exact dstRes.valid
  · rw [stk]; exact sh.addValid
  · intro side; cases side
    · rw [stk, fst]; exact sh.addAcc
    · rw [stk, snd]
      intro p h
      exact lit.apart p ⟨add_stack_inside s rights.valid p h.1, h.2⟩
  · rw [stk, dst]
    intro p h
    exact dstRes.stackAway p ⟨add_stack_inside s rights.valid p h.1, h.2⟩
  · intro op p h; exact code.stackPool op p ⟨add_stack_inside s rights.valid p h.1, h.2⟩
  · intro p h; exact code.stackOne p ⟨add_stack_inside s rights.valid p h.1, h.2⟩
  · intro r p h; exact code.stackCode r p ⟨add_stack_inside s rights.valid p h.1, h.2⟩
  · intro op; rw [dst]; exact dstRes.poolAway op
  · rw [dst]; exact dstRes.oneAway
  · intro r; rw [dst]; exact dstRes.codeAway r
  · intro side; right; cases side
    · rw [dst, fst]
      intro p h
      exact dstRes.stackAway p ⟨acc_inside s rights.valid p h.2, h.1⟩
    · rw [dst, snd]; exact dstRes.literalAway
  · intro side; cases side
    · rw [fst]; exact ws.accRead
    · rw [snd]
      intro i aligned fits
      simpa [literalRegion, pointRegion] using
        Crypto.P256.PointAdd.RISCV64.read64_granted s.mem (literalRegion s) lit.readable lit.aligned i aligned fits
  · rw [stk]; exact ws.addRead
  · rw [stk]; exact ws.addWrite
  · rw [dst]; exact dstRes.writable
  · intro side; cases side
    · change (s.reg 10#5).toNat % 8 = 0
      rw [first]; exact al.acc
    · change (s.reg 11#5).toNat % 8 = 0
      rw [second]; exact lit.aligned
  · change (s.reg 12#5).toNat % 8 = 0
    rw [output]; exact dstRes.aligned

#print axioms final_resources
end Crypto.BlsG1Mul.Standard.RISCV64
