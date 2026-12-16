import Proofs.BlsG2InSubgroup.ARMGrants

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5500000

namespace Crypto.BlsG2InSubgroup.ARM64
open Arm64 (Instr State Reg)
open Crypto.BlsG2InSubgroupImage
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305 (Word)

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsG2Double (pointRegion readPoint decode)
open Crypto.BlsG2Mul (Holds Canonical)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

variable {base : Word} {c : Invocation base} {s : State} {a d : Slot}
  {q : EthLib.Cryptography.Bls.G2}

theorem psi_canonical {m : Arm64.Memory} {p : Word} (h : Holds m p q) :
    BlsG2Neg.Valid (BlsPsi2.readPoint m p) := by
  rw [Crypto.BlsClearCofactor.read_point]
  exact BlsG2Double.input_canonical ⟨p,p,p,pointRegion p⟩ m h.canonical

def psiResources (h : Nested c s .psi) (x : s.readReg64 .x0 = loc c.cpu a)
    (y : s.readReg64 .x1 = loc c.cpu d) (ne : a ≠ d) (dst : d ≠ .input)
    (src : Holds s.mem (loc c.cpu a) q) : BlsPsi.ARM64.Invocation (target base .psi) := by
  have pt : BlsPsi.ARM64.pointArea s = slot c.cpu a := congrArg pointRegion x
  have out : BlsPsi.ARM64.resultArea s = slot c.cpu d := congrArg pointRegion y
  have write (p : Word) (hit : (BlsPsi.ARM64.scope (target base .psi) s).exclusive p) :
      (scopeAt base c.cpu).exclusive p := by
    rcases hit with dest|sp
    · exact .inl (c.inStack d dst p (out ▸ dest))
    · exact .inl (h.inside p sp)
  exact {
    cpu := s
    pc := h.pc
    live := h.live
    alignedPC := h.pc_aligned
    alignedSP := h.aligned
    alignedReturn := h.link
    alignedPoint := by rw [pt];exact c.layout.aligned a
    stackAvailable := h.available
    pointValid := by rw [pt];exact c.layout.valid a
    stackPoint := by rw [pt];exact h.apart a
    alignedResult := by rw [out];exact c.layout.aligned d
    resultValid := by rw [out];exact c.layout.valid d
    stackResult := by rw [out];exact h.apart d
    resultPoint := by rw [out,pt];exact c.layout.apart d a ne.symm
    validCode := fun i => c.codeValid (.psi i)
    loaded := fun i => h.code (.psi i)
    readPoint := by rw [pt];exact h.readSlot a
    writeResult := by rw [out];exact h.writeSlot dst
    readStack := h.readStack
    writeStack := h.writeStack
    readConstants := fun p hit => h.readPool p (.inr (.inl hit))
    noCodeWrite := by
      rintro p hit ⟨i,ip⟩
      exact c.separate p (write p hit) (.inl ⟨.psi i,ip⟩)
    noConstantWrite := fun p hit constant => c.separate p (write p hit) (.inr (.inl (.inr (.inl constant))))
    canonical := by rw [pt];exact psi_canonical src
    multipliersValid := h.tables.psi.multipliersValid
    multipliersAligned := h.tables.psi.multipliersAligned
    xMultiplierValue := h.tables.psi.xMultiplierValue
    yMultiplierValue := h.tables.psi.yMultiplierValue
    oneValid := h.tables.psi.oneValid
    oneValue := h.tables.psi.oneValue
    mulSquareValid := h.tables.psi.mulSquareValid
    mulSquare := h.tables.psi.mulSquare
    mulPoolValid := h.tables.psi.mulPoolValid
    mulModulus := h.tables.psi.mulModulus
    mulInverse := h.tables.psi.mulInverse
    negPoolValid := h.tables.psi.negPoolValid
    negPool := h.tables.psi.negPool
    affineSquareValid := h.tables.psi.affineSquareValid
    affineExponentValid := h.tables.psi.affineExponentValid
    affineExponentAligned := h.tables.psi.affineExponentAligned
    affineOneValid := h.tables.psi.affineOneValid
    affineModulusValid := h.tables.psi.affineModulusValid
    affineExponent := h.tables.psi.affineExponent
    affineOne := h.tables.psi.affineOne
    affineModulus := h.tables.psi.affineModulus
    affineInverse := h.tables.psi.affineInverse
    affineSquare := h.tables.psi.affineSquare
    affineMulPoolValid := h.tables.psi.affineMulPoolValid
    affineInverseAddValid := h.tables.psi.affineInverseAddValid
    affineInverseNegateValid := h.tables.psi.affineInverseNegateValid
    affineSquarePoolValid := h.tables.psi.affineSquarePoolValid
    affineMulPoolValue := h.tables.psi.affineMulPoolValue
    affineMulPoolInverse := h.tables.psi.affineMulPoolInverse
    affineInverseAddValue := h.tables.psi.affineInverseAddValue
    affineInverseNegateValue := h.tables.psi.affineInverseNegateValue
    affineSquarePoolValue := h.tables.psi.affineSquarePoolValue
  }

def psi2Resources (h : Nested c s .psi2) (x : s.readReg64 .x0 = loc c.cpu a)
    (dst : a ≠ .input)
    (src : Holds s.mem (loc c.cpu a) q) : BlsPsi2.ARM64.Invocation (target base .psi2) := by
  have pt : BlsPsi2.ARM64.pointArea s = slot c.cpu a := congrArg pointRegion x
  have write (p : Word) (hit : (BlsPsi2.ARM64.scope (target base .psi2) s).exclusive p) :
      (scopeAt base c.cpu).exclusive p := by
    rcases hit with dest|sp
    · exact .inl (c.inStack a dst p (pt ▸ dest))
    · exact .inl (h.inside p sp)
  exact {
    cpu := s
    pc := h.pc
    live := h.live
    alignedPC := h.pc_aligned
    alignedSP := h.aligned
    alignedReturn := h.link
    alignedPoint := by rw [pt];exact c.layout.aligned a
    stackAvailable := h.available
    pointValid := by rw [pt];exact c.layout.valid a
    stackPoint := by rw [pt];exact h.apart a
    validCode := fun i => c.codeValid (.psi2 i)
    loaded := fun i => h.code (.psi2 i)
    readPoint := by rw [pt];exact h.readSlot a
    writePoint := by rw [pt];exact h.writeSlot dst
    readStack := h.readStack
    writeStack := h.writeStack
    readConstants := fun p hit => h.readPool p (.inr (.inr (.inl hit)))
    noCodeWrite := by
      rintro p hit ⟨i,ip⟩
      exact c.separate p (write p hit) (.inl ⟨.psi2 i,ip⟩)
    noConstantWrite := fun p hit constant => c.separate p (write p hit) (.inr (.inl (.inr (.inr (.inl constant)))))
    canonical := by rw [pt];exact psi_canonical src
    scalarValid := h.tables.psi2.scalarValid
    scalarAligned := h.tables.psi2.scalarAligned
    scalarValue := h.tables.psi2.scalarValue
    oneValid := h.tables.psi2.oneValid
    oneValue := h.tables.psi2.oneValue
    mulPoolValid := h.tables.psi2.mulPoolValid
    mulModulus := h.tables.psi2.mulModulus
    mulInverse := h.tables.psi2.mulInverse
    mulPoolAligned := h.tables.psi2.mulPoolAligned
    negPoolAligned := h.tables.psi2.negPoolAligned
    negPoolValid := h.tables.psi2.negPoolValid
    negPool := h.tables.psi2.negPool
    affineSquareValid := h.tables.psi2.affineSquareValid
    affineExponentValid := h.tables.psi2.affineExponentValid
    affineExponentAligned := h.tables.psi2.affineExponentAligned
    affineOneValid := h.tables.psi2.affineOneValid
    affineModulusValid := h.tables.psi2.affineModulusValid
    affineExponent := h.tables.psi2.affineExponent
    affineOne := h.tables.psi2.affineOne
    affineModulus := h.tables.psi2.affineModulus
    affineInverse := h.tables.psi2.affineInverse
    affineSquare := h.tables.psi2.affineSquare
    affineMulPoolValid := h.tables.psi2.affineMulPoolValid
    affineInverseAddValid := h.tables.psi2.affineInverseAddValid
    affineInverseNegateValid := h.tables.psi2.affineInverseNegateValid
    affineSquarePoolValid := h.tables.psi2.affineSquarePoolValid
    affineMulPoolValue := h.tables.psi2.affineMulPoolValue
    affineMulPoolInverse := h.tables.psi2.affineMulPoolInverse
    affineInverseAddValue := h.tables.psi2.affineInverseAddValue
    affineInverseNegateValue := h.tables.psi2.affineInverseNegateValue
    affineSquarePoolValue := h.tables.psi2.affineSquarePoolValue
  }

end Crypto.BlsG2InSubgroup.ARM64
