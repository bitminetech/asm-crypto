import Proofs.BlsHashToG2Point.ClearSpace
import Proofs.BlsHashToG2Point.Operands
import Proofs.BlsHashToG2Point.ARMFieldSetup
import Proofs.BlsHashToG2Point.ARMSwuSetup
import Proofs.BlsHashToG2Point.ARMIsoSetup
import Proofs.BlsHashToG2Point.ARMAddSetup

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.ARM64.Stages

structure Entry (l : Layout) (base : BitVec 64) (s : Arm64.State) : Prop where
  room : Room l (s.sp) 2912
  pc : s.pc = base
  aligned : s.spAligned = true
  link : (s.readReg64 .lr).toNat % 4 = 0
  live : s.status = .Running
  bufferRead : ∀ p, l.buffer p → s.mem.canRead p 1 = true
  bufferWrite : ∀ p, l.buffer p → s.mem.canWrite p 1 = true
  stackRead : ∀ p, (HMACSHA256.stackRegion (s.sp) 2912).Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (HMACSHA256.stackRegion (s.sp) 2912).Contains p → s.mem.canWrite p 1 = true

namespace Field

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Poly1305.ARM64 (routineImage)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.BlsFpFromBytes64 (radixSquared radixCubed)
open Crypto.BlsFpFromBytes64.ARM64

structure Placement (l : Layout) (base : BitVec 64) (s : Arm64.State) : Prop where
  workCode : ∀ i, l.work.Disjoint (imageRegion base i)
  workTable : ∀ i, l.work.Disjoint (tableRegion base i)
  stackCode : ∀ i, (stack s).Disjoint (imageRegion base i)
  stackTable : ∀ i, (stack s).Disjoint (tableRegion base i)
  alignedPC : base.toNat % 4 = 0
  loaded : ∀ image, (imageAt base image).CodeLoaded s.mem
  codeValid : ∀ image, (imageRegion base image).Valid
  tableValid : ∀ table, (tableRegion base table).Valid
  tableRead : ∀ t p, (tableRegion base t).Contains p → s.mem.canRead p 1 = true
  alignedTable : ∀ t, (tableRegion base t).base.toNat % 8 = 0
  mulModulus : readWords s.mem (tableRegion base .mulModulus).base = Crypto.BlsFpNeg.modulusWords
  mulInverse : s.mem.read64 ((tableRegion base .mulModulus).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  addModulus : readWords s.mem (tableRegion base .addModulus).base = Crypto.BlsFpNeg.modulusWords
  squaredValue : (readWords s.mem (tableRegion base .radixSquared).base).value = radixSquared
  cubedValue : (readWords s.mem (tableRegion base .radixCubed).base).value = radixCubed

variable {l : Layout} {base : BitVec 64} {s : Arm64.State}

theorem supply (k : Fin 4) (h : Entry l base s) (p : Placement l base s)
    (op : s.readReg64 .x0 = l.addr (.chunk k) ∧ s.readReg64 .x1 = l.addr (.limb k))
    : Convert.Setup l k base s where
  room := h.room.narrow (by decide : 272 ≤ 2912)
  src := by change (⟨s.readReg64 .x0,64⟩ : Crypto.Baseline.Region) = _; rw [op.1]; rfl
  dst := by change (⟨s.readReg64 .x1,48⟩ : Crypto.Baseline.Region) = _; rw [op.2]; rfl
  workCode := p.workCode
  workTable := p.workTable
  stackCode := p.stackCode
  stackTable := p.stackTable
  workRead := fun p hit => h.bufferRead p (.inl hit)
  workWrite := fun p hit => h.bufferWrite p (.inl hit)
  stackRead := fun p hit => h.stackRead p (h.room.sub (by decide : 272 ≤ 2912) hit)
  stackWrite := fun p hit => h.stackWrite p (h.room.sub (by decide : 272 ≤ 2912) hit)
  pc := h.pc
  live := h.live
  alignedPC := p.alignedPC
  loaded := p.loaded
  codeValid := p.codeValid
  tableValid := p.tableValid
  tableRead := p.tableRead
  alignedStack := h.aligned
  alignedReturn := h.link
  alignedTable := p.alignedTable
  mulModulus := p.mulModulus
  mulInverse := p.mulInverse
  addModulus := p.addModulus
  squaredValue := p.squaredValue
  cubedValue := p.cubedValue

theorem field0 (h : Entry l base s) (p : Placement l base s)
    (op : Phase.Operands l (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2) .field0)
    : Convert.Setup l 0 base s := supply 0 h p op

theorem field1 (h : Entry l base s) (p : Placement l base s)
    (op : Phase.Operands l (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2) .field1)
    : Convert.Setup l 1 base s := supply 1 h p op

theorem field2 (h : Entry l base s) (p : Placement l base s)
    (op : Phase.Operands l (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2) .field2)
    : Convert.Setup l 2 base s := supply 2 h p op

theorem field3 (h : Entry l base s) (p : Placement l base s)
    (op : Phase.Operands l (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2) .field3)
    : Convert.Setup l 3 base s := supply 3 h p op

end Field

namespace Swu

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.Baseline
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside stackRegion stackRegion_valid)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.BlsSimpleSwu.ARM64
open Crypto.BlsSimpleSwu (encoded_reduced)
open Crypto.BlsFp6Mul (fromFp2 reduced)

structure Placement (l : Layout) (base : BitVec 64) (s : State) : Prop where
  workCode : ∀ i, l.work.Disjoint (codeArea base i)
  workLiteral : ∀ i, l.work.Disjoint (literalArea base i)
  frameCode : ∀ i, (frame s).Disjoint (codeArea base i)
  frameLiteral : ∀ i, (frame s).Disjoint (literalArea base i)
  placement : ∀ i j, j < (imageAt base i).code.length →
    (codeArea base i).Contains ((imageAt base i).base + BitVec.ofNat 64 j)
  alignedPC : base.toNat % 8 = 0
  validCode : ∀ i, (codeArea base i).Valid
  validLiteral : ∀ k, (literalArea base k).Valid
  alignedLiteral : ∀ k, (literalArea base k).base.toNat % 8 = 0
  loaded : ∀ i, (imageAt base i).CodeLoaded s.mem
  readLiteral : ∀ k p, (literalArea base k).Contains p → s.mem.canRead p 1 = true
  constants : Constants base s.mem

variable {l : Layout} {base : BitVec 64} {s : State}

theorem supply (k : Fin 2) (h : Entry l base s) (p : Placement l base s)
    (op : s.readReg64 .x0 = l.addr (.xy k) ∧ s.readReg64 .x1 = l.addr (.u k))
    (data : l.ready s.mem k)
    : MapCall.Setup l k base s where
  room := h.room.narrow (by decide : 2432 ≤ 2912)
  src := by change (⟨s.readReg64 .x1,96⟩ : Crypto.Baseline.Region) = _; rw [op.2]; rfl
  dst := by change (⟨s.readReg64 .x0,192⟩ : Crypto.Baseline.Region) = _; rw [op.1]; rfl
  data := data
  workCode := p.workCode
  workLiteral := p.workLiteral
  frameCode := p.frameCode
  frameLiteral := p.frameLiteral
  workRead := fun p hit => h.bufferRead p (.inl hit)
  workWrite := fun p hit => h.bufferWrite p (.inl hit)
  placement := p.placement
  atEntry := h.pc
  live := h.live
  alignedPC := p.alignedPC
  alignedSP := h.aligned
  alignedReturn := h.link
  validCode := p.validCode
  validLiteral := p.validLiteral
  alignedLiteral := p.alignedLiteral
  loaded := p.loaded
  readFrame := fun p hit => h.stackRead p (h.room.sub (by decide : 2432 ≤ 2912) hit)
  writeFrame := fun p hit => h.stackWrite p (h.room.sub (by decide : 2432 ≤ 2912) hit)
  readLiteral := p.readLiteral
  constants := p.constants

theorem swu0 (h : Entry l base s) (p : Placement l base s)
    (op : Phase.Operands l (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2) .swu0)
    (data : Phase.Input l s.mem .swu0)
    : MapCall.Setup l 0 base s := supply 0 h p op data

theorem swu1 (h : Entry l base s) (p : Placement l base s)
    (op : Phase.Operands l (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2) .swu1)
    (data : Phase.Input l s.mem .swu1)
    : MapCall.Setup l 1 base s := supply 1 h p op data

end Swu

namespace Iso

open Crypto.BlsIsoMapG2.ARM64
open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion stackRegion_valid stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)

structure Placement (l : Layout) (base : Address) (s : State) : Prop where
  curve : Table (inputValue s)
  curveValid : (inputArea s true).Valid
  curveAligned : ((layout s).inputBase true).toNat % 8 = 0
  curveWork : (inputArea s true).Disjoint l.work
  curveStack : (inputArea s true).Disjoint (frame s)
  curveRead : ∀ p, (inputArea s true).Contains p → s.mem.canRead p 1 = true
  noCode : ∀ p, l.work.Contains p ∨ (frame s).Contains p → ¬ codeMember base p
  noLiteral : ∀ p, l.work.Contains p ∨ (frame s).Contains p → ¬ constantMember base p
  alignedPC : base.toNat % 4 = 0
  validCode : ∀ i, (codeArea base i).Valid
  loaded : ∀ i, (imageAt base i).CodeLoaded s.mem
  alignedBase : base.toNat % 8 = 0
  poolValid : (constantPool base).Valid
  squarePoolValid : ∀ op, (squarePool base op).Valid
  squarePoolAligned : ∀ op, (squarePool base op).base.toNat % 8 = 0
  squareModuli : ∀ op, readWords s.mem (squarePool base op).base = modulusWords
  squareInverse : s.mem.read64 ((squarePool base .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  poolModulus : readWords s.mem (constantPool base).base = modulusWords
  poolInverse : s.mem.read64 ((constantPool base).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  validSquare : (mulConstants base).Valid
  exponentValid : (Crypto.BlsFpInverse.ARM64.Standard.exponentArea
    (Crypto.BlsFp2Inverse.ARM64.inverseAt (inverseBase base))).Valid
  exponentAligned : (Crypto.BlsFpInverse.ARM64.Standard.exponentArea
    (Crypto.BlsFp2Inverse.ARM64.inverseAt (inverseBase base))).base.toNat % 8 = 0
  oneValid : (Crypto.BlsFpInverse.ARM64.Standard.oneArea
    (Crypto.BlsFp2Inverse.ARM64.inverseAt (inverseBase base))).Valid
  modulusValid : (Crypto.BlsFpInverse.ARM64.Standard.modulusArea
    (Crypto.BlsFp2Inverse.ARM64.inverseAt (inverseBase base))).Valid
  addConstantsValid : (Crypto.BlsFp2Inverse.ARM64.addConstants (inverseBase base)).Valid
  negateConstantsValid : (Crypto.BlsFp2Inverse.ARM64.negateConstants (inverseBase base)).Valid
  addConstantsValue : readWords s.mem (Crypto.BlsFp2Inverse.ARM64.addConstants (inverseBase base)).base = modulusWords
  negateConstantsValue : readWords s.mem (Crypto.BlsFp2Inverse.ARM64.negateConstants (inverseBase base)).base = modulusWords
  readConstants : ∀ p, constantMember base p → s.mem.canRead p 1 = true
  exponentValue : (readWords s.mem (Crypto.BlsFpInverse.ARM64.Standard.exponentArea
    (Crypto.BlsFp2Inverse.ARM64.inverseAt (inverseBase base))).base).value =
    EthLib.Cryptography.Bls.Fp.modulus - 2
  oneValue : (readWords s.mem (Crypto.BlsFpInverse.ARM64.Standard.oneArea
    (Crypto.BlsFp2Inverse.ARM64.inverseAt (inverseBase base))).base).value =
    Crypto.BlsFpPow.montgomeryOne
  modulusValue : readWords s.mem (Crypto.BlsFpInverse.ARM64.Standard.modulusArea
    (Crypto.BlsFp2Inverse.ARM64.inverseAt (inverseBase base))).base = modulusWords
  inverseValue : s.mem.read64 ((Crypto.BlsFpInverse.ARM64.Standard.modulusArea
    (Crypto.BlsFp2Inverse.ARM64.inverseAt (inverseBase base))).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  squareValue : Crypto.Kzg.FrMul.pack
    (Crypto.BlsFp2Mul.ARM64.readWords s.mem (mulConstants base).base 12) = modulus * modulus

variable {l : Layout} {base : Address} {s : State}

theorem supply (k : Fin 2) (h : Entry l base s) (p : Placement l base s)
    (op : s.readReg64 .x0 = l.addr (.xy k) ∧ s.readReg64 .x1 = l.addr (.q k))
    (data : Reduced s.mem (l.addr (.xy k)))
    : IsoCall.Setup l k base s where
  room := h.room.narrow (by decide : 1744 ≤ 2912)
  src := op.1
  dst := op.2
  data := data
  curve := p.curve
  curveValid := p.curveValid
  curveAligned := p.curveAligned
  curveWork := p.curveWork
  curveStack := p.curveStack
  workRead := fun p hit => h.bufferRead p (.inl hit)
  workWrite := fun p hit => h.bufferWrite p (.inl hit)
  curveRead := p.curveRead
  noCode := p.noCode
  noLiteral := p.noLiteral
  pc := h.pc
  live := h.live
  alignedPC := p.alignedPC
  alignedSP := h.aligned
  alignedReturn := h.link
  validCode := p.validCode
  loaded := p.loaded
  alignedBase := p.alignedBase
  poolValid := p.poolValid
  squarePoolValid := p.squarePoolValid
  squarePoolAligned := p.squarePoolAligned
  squareModuli := p.squareModuli
  squareInverse := p.squareInverse
  poolModulus := p.poolModulus
  poolInverse := p.poolInverse
  validSquare := p.validSquare
  exponentValid := p.exponentValid
  exponentAligned := p.exponentAligned
  oneValid := p.oneValid
  modulusValid := p.modulusValid
  addConstantsValid := p.addConstantsValid
  negateConstantsValid := p.negateConstantsValid
  addConstantsValue := p.addConstantsValue
  negateConstantsValue := p.negateConstantsValue
  readStack := fun p hit => h.stackRead p (h.room.sub (by decide : 1744 ≤ 2912) hit)
  writeStack := fun p hit => h.stackWrite p (h.room.sub (by decide : 1744 ≤ 2912) hit)
  readConstants := p.readConstants
  exponentValue := p.exponentValue
  oneValue := p.oneValue
  modulusValue := p.modulusValue
  inverseValue := p.inverseValue
  squareValue := p.squareValue

theorem iso0 (h : Entry l base s) (p : Placement l base s)
    (op : Phase.Operands l (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2) .iso0)
    (data : Phase.Input l s.mem .iso0)
    : IsoCall.Setup l 0 base s := supply 0 h p op data

theorem iso1 (h : Entry l base s) (p : Placement l base s)
    (op : Phase.Operands l (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2) .iso1)
    (data : Phase.Input l s.mem .iso1)
    : IsoCall.Setup l 1 base s := supply 1 h p op data

end Iso

namespace Add

open Crypto.BlsG2Add.ARM64
open Crypto.BlsG2Add (source projections generic x86DoubleDelta x86Calls riscvReturnFetchSuffix riscvInstructions)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsFp6Mul (reduced)
open Crypto.Kzg.FrMul (pack)
open Crypto.BlsFpNeg (Words modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpSub.ARM64 (Reads Writes)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

structure Placement (l : Layout) (base : BitVec 64) (s : Arm64.State) : Prop where
  code : ImagesLoaded base s
  codeValid : ∀ image, (imageRegion base image).Valid
  poolValid : (constantPool base).Valid
  squaredValid : (squaredPool base).Valid
  stackPool : (stackRegion s).Disjoint (constantPool base)
  stackSquared : (stackRegion s).Disjoint (squaredPool base)
  stackCode : ∀ image, (stackRegion s).Disjoint (imageRegion base image)
  workPool : l.work.Disjoint (constantPool base)
  workSquared : l.work.Disjoint (squaredPool base)
  workCode : ∀ image, l.work.Disjoint (imageRegion base image)
  readPool : ∀ p, (constantPool base).Contains p → s.mem.canRead p 1 = true
  readSquared : ∀ p, (squaredPool base).Contains p → s.mem.canRead p 1 = true
  modulusMatches : readWords s.mem (constantPool base).base = modulusWords
  inverseMatches : s.mem.read64 ((constantPool base).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  squaredMatches : pack (BlsFp2Mul.ARM64.readWords s.mem (squaredPool base).base 12) = BlsFpNeg.modulus * BlsFpNeg.modulus
  alignedBase : base.toNat % 8 = 0
  squarePoolValid : ∀ operation, (squarePool base operation).Valid
  stackSquarePool : ∀ operation, (stackRegion s).Disjoint (squarePool base operation)
  workSquarePool : ∀ operation, l.work.Disjoint (squarePool base operation)
  readSquarePool : ∀ operation p, (squarePool base operation).Contains p → s.mem.canRead p 1 = true
  squareModuli : ∀ operation, readWords s.mem (squarePool base operation).base = modulusWords
  squareInverse : s.mem.read64 ((squarePool base .multiply).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  oneValid : (oneRegion base).Valid
  stackOne : (stackRegion s).Disjoint (oneRegion base)
  workOne : l.work.Disjoint (oneRegion base)
  readOne : ∀ p, (oneRegion base).Contains p → s.mem.canRead p 1 = true
  oneMatches : (readWords s.mem (oneRegion base).base).value = 2^384 % modulus

variable {l : Layout} {base : BitVec 64} {s : Arm64.State}

theorem add (h : Entry l base s) (p : Placement l base s)
    (op : Phase.Operands l (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2) .add)
    (data : Phase.Input l s.mem .add)
    : AddCall.Setup l base s := by
  unfold Phase.Operands at op
  exact {
    room := h.room.narrow (by decide : 2048 ≤ 2912)
    first := op.1
    second := op.2.1
    dst := op.2.2
    data := data
    workRead := fun p hit => h.bufferRead p (.inl hit)
    workWrite := fun p hit => h.bufferWrite p (.inl hit)
    pc := h.pc
    live := h.live
    code := p.code
    codeValid := p.codeValid
    poolValid := p.poolValid
    squaredValid := p.squaredValid
    stackPool := p.stackPool
    stackSquared := p.stackSquared
    stackCode := p.stackCode
    workPool := p.workPool
    workSquared := p.workSquared
    workCode := p.workCode
    readPool := p.readPool
    readSquared := p.readSquared
    readStack := fun p hit => h.stackRead p (h.room.sub (by decide : 2048 ≤ 2912) hit)
    writeStack := fun p hit => h.stackWrite p (h.room.sub (by decide : 2048 ≤ 2912) hit)
    aligned := h.aligned
    alignedReturn := h.link
    modulusMatches := p.modulusMatches
    inverseMatches := p.inverseMatches
    squaredMatches := p.squaredMatches
    alignedBase := p.alignedBase
    squarePoolValid := p.squarePoolValid
    stackSquarePool := p.stackSquarePool
    workSquarePool := p.workSquarePool
    readSquarePool := p.readSquarePool
    squareModuli := p.squareModuli
    squareInverse := p.squareInverse
    oneValid := p.oneValid
    stackOne := p.stackOne
    workOne := p.workOne
    readOne := p.readOne
    oneMatches := p.oneMatches
  }

end Add

#print axioms Field.supply
#print axioms Field.field0
#print axioms Field.field1
#print axioms Field.field2
#print axioms Field.field3
#print axioms Swu.supply
#print axioms Swu.swu0
#print axioms Swu.swu1
#print axioms Iso.supply
#print axioms Iso.iso0
#print axioms Iso.iso1
#print axioms Add.add

end Crypto.BlsHashToG2Point.ARM64.Stages
