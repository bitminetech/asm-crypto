import Proofs.BlsHashToG2Point.ClearSpace
import Proofs.BlsHashToG2Point.Operands
import Proofs.BlsHashToG2Point.RISCVFieldSetup
import Proofs.BlsHashToG2Point.RISCVSwuSetup
import Proofs.BlsHashToG2Point.RISCVIsoSetup
import Proofs.BlsHashToG2Point.RISCVAddSetup

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.RISCV64.Stages

open Crypto.RISCV64 (CPU)

structure Entry (l : Layout) (base : BitVec 64) (s : CPU) : Prop where
  room : Room l (s.reg 2) 2976
  pc : s.pc = base
  aligned : (s.reg 2).toNat % 16 = 0
  link : (s.reg 1).toNat % 2 = 0
  bufferRead : ∀ p, l.buffer p → s.mem.canRead p 1 = true
  bufferWrite : ∀ p, l.buffer p → s.mem.canWrite p 1 = true
  stackRead : ∀ p, (HMACSHA256.stackRegion (s.reg 2) 2976).Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (HMACSHA256.stackRegion (s.reg 2) 2976).Contains p → s.mem.canWrite p 1 = true

namespace Field

open Crypto.RISCV64 (CPU Addr Memory)
open Crypto.Baseline (Region BorrowScope)
open Crypto.BlsFpSub.RISCV64 (readLimbs)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.P256.ModAdd.RISCV64.Linked (Loaded)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFpFromBytes64 (radixSquared radixCubed)
open Crypto.BlsFpFromBytes64.RISCV64

structure Placement (l : Layout) (base : BitVec 64) (s : CPU) : Prop where
  workCode : ∀ i, l.work.Disjoint (imageRegion base i)
  workTable : ∀ i, l.work.Disjoint (tableRegion base i)
  stackCode : ∀ i, (stack s).Disjoint (imageRegion base i)
  stackTable : ∀ i, (stack s).Disjoint (tableRegion base i)
  baseAligned : base.toNat % 2 = 0
  loaded : ∀ (im : Image), Loaded im.bytes (im.address base) s.mem
  executable : ∀ (im : Image), s.mem.canExec (im.address base) (byteLength im.bytes + 2) = true
  codeValid : ∀ i, (imageRegion base i).Valid
  tableValid : ∀ t, (tableRegion base t).Valid
  readTable : ∀ t p, (tableRegion base t).Contains p → s.mem.canRead p 1 = true
  tableAligned : ∀ t, (tableRegion base t).base.toNat % 8 = 0
  mulModulus : readLimbs s.mem (tableRegion base .mulModulus).base = Crypto.BlsFpNeg.modulusWords
  mulInverse : s.mem.read64 ((tableRegion base .mulModulus).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  addModulus : readLimbs s.mem (tableRegion base .addModulus).base = Crypto.BlsFpNeg.modulusWords
  squaredValue : (readLimbs s.mem (tableRegion base .radixSquared).base).value = radixSquared
  cubedValue : (readLimbs s.mem (tableRegion base .radixCubed).base).value = radixCubed

variable {l : Layout} {base : BitVec 64} {s : CPU}

theorem supply (k : Fin 4) (h : Entry l base s) (p : Placement l base s)
    (op : s.reg 10 = l.addr (.chunk k) ∧ s.reg 11 = l.addr (.limb k))
    : Convert.Setup l k base s where
  room := h.room.narrow (by decide : 336 ≤ 2976)
  src := by change (⟨s.reg 10,64⟩ : Crypto.Baseline.Region) = _; rw [op.1]; rfl
  dst := by change (⟨s.reg 11,48⟩ : Crypto.Baseline.Region) = _; rw [op.2]; rfl
  workCode := p.workCode
  workTable := p.workTable
  stackCode := p.stackCode
  stackTable := p.stackTable
  workRead := fun p hit => h.bufferRead p (.inl hit)
  workWrite := fun p hit => h.bufferWrite p (.inl hit)
  stackRead := fun p hit => h.stackRead p (h.room.sub (by decide : 336 ≤ 2976) hit)
  stackWrite := fun p hit => h.stackWrite p (h.room.sub (by decide : 336 ≤ 2976) hit)
  pc := h.pc
  baseAligned := p.baseAligned
  loaded := p.loaded
  executable := p.executable
  codeValid := p.codeValid
  tableValid := p.tableValid
  readTable := p.readTable
  tableAligned := p.tableAligned
  stackAligned := h.aligned
  returnAligned := h.link
  mulModulus := p.mulModulus
  mulInverse := p.mulInverse
  addModulus := p.addModulus
  squaredValue := p.squaredValue
  cubedValue := p.cubedValue

theorem field0 (h : Entry l base s) (p : Placement l base s)
    (op : Phase.Operands l (s.reg 10) (s.reg 11) (s.reg 12) .field0)
    : Convert.Setup l 0 base s := supply 0 h p op

theorem field1 (h : Entry l base s) (p : Placement l base s)
    (op : Phase.Operands l (s.reg 10) (s.reg 11) (s.reg 12) .field1)
    : Convert.Setup l 1 base s := supply 1 h p op

theorem field2 (h : Entry l base s) (p : Placement l base s)
    (op : Phase.Operands l (s.reg 10) (s.reg 11) (s.reg 12) .field2)
    : Convert.Setup l 2 base s := supply 2 h p op

theorem field3 (h : Entry l base s) (p : Placement l base s)
    (op : Phase.Operands l (s.reg 10) (s.reg 11) (s.reg 12) .field3)
    : Convert.Setup l 3 base s := supply 3 h p op

end Field

namespace Swu

open Crypto.RISCV64 (CPU Addr Memory)
open Crypto.RISCV64.SailPort (RAMWindow ChunkCodePlacement)
open Crypto.Baseline (Region BorrowScope)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd.RISCV64.Linked (Loaded)
open Crypto.HMACSHA256 (stackRegion_valid)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.BlsFpPow.RISCV64.Standard (Window)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpNeg (modulus modulusWords)
open EthLib.Cryptography.Bls.HashToCurve (Aprime Bprime Z)
open BlsFp6Mul (fromFp2 reduced)
open Crypto.BlsSimpleSwu.RISCV64
open Crypto.BlsSimpleSwu (encoded_reduced)
open Crypto.BlsFp6Mul (fromFp2 reduced)

structure Placement (l : Layout) (base : BitVec 64) (s : CPU) : Prop where
  workCode : ∀ i, l.work.Disjoint (codeArea s i)
  workLiteral : ∀ i, l.work.Disjoint (literalArea s i)
  frameCode : ∀ i, (frame s).Disjoint (codeArea s i)
  frameLiteral : ∀ i, (frame s).Disjoint (literalArea s i)
  ram : ∀ b, RAMWindow (l.addr b) (l.area b).bytes
  encoded : ∀ i : Image, Loaded i.bytes (i.address s) s.mem
  placed : ∀ i : Image, ChunkCodePlacement i.bytes (i.address s) s.mem
  alignedCode : ∀ i : Image, (i.address s).toNat % 2 = 0
  validCode : ∀ i, (codeArea s i).Valid
  stackRAM : RAMWindow (frame s).base 2544
  literals : ∀ k, Window (literalArea s k)
  readLiteral : ∀ k p, (literalArea s k).Contains p → s.mem.canRead p 1 = true
  constants : Constants s s.mem

variable {l : Layout} {base : BitVec 64} {s : CPU}

theorem supply (k : Fin 2) (h : Entry l base s) (p : Placement l base s)
    (op : s.reg 10 = l.addr (.xy k) ∧ s.reg 11 = l.addr (.u k))
    (data : l.ready s.mem k)
    : MapCall.Setup l k base s where
  room := h.room.narrow (by decide : 2544 ≤ 2976)
  src := by change (⟨s.reg 11,96⟩ : Crypto.Baseline.Region) = _; rw [op.2]; rfl
  dst := by change (⟨s.reg 10,192⟩ : Crypto.Baseline.Region) = _; rw [op.1]; rfl
  data := data
  workCode := p.workCode
  workLiteral := p.workLiteral
  frameCode := p.frameCode
  frameLiteral := p.frameLiteral
  workRead := fun p hit => h.bufferRead p (.inl hit)
  workWrite := fun p hit => h.bufferWrite p (.inl hit)
  ram := p.ram
  pc := h.pc
  encoded := p.encoded
  placed := p.placed
  alignedCode := p.alignedCode
  validCode := p.validCode
  alignedReturn := h.link
  stackAligned := h.aligned
  stackRAM := p.stackRAM
  literals := p.literals
  readFrame := fun p hit => h.stackRead p (h.room.sub (by decide : 2544 ≤ 2976) hit)
  writeFrame := fun p hit => h.stackWrite p (h.room.sub (by decide : 2544 ≤ 2976) hit)
  readLiteral := p.readLiteral
  constants := p.constants

theorem swu0 (h : Entry l base s) (p : Placement l base s)
    (op : Phase.Operands l (s.reg 10) (s.reg 11) (s.reg 12) .swu0)
    (data : Phase.Input l s.mem .swu0)
    : MapCall.Setup l 0 base s := supply 0 h p op data

theorem swu1 (h : Entry l base s) (p : Placement l base s)
    (op : Phase.Operands l (s.reg 10) (s.reg 11) (s.reg 12) .swu1)
    (data : Phase.Input l s.mem .swu1)
    : MapCall.Setup l 1 base s := supply 1 h p op data

end Swu

namespace Iso

open Crypto.BlsIsoMapG2.RISCV64
open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort (RAMWindow ChunkCodePlacement)
open Crypto.BlsFpPow.RISCV64.Standard (Window)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion stackRegion_valid stackRegion_slice)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay)

structure Placement (l : Layout) (base : Address) (sc : BorrowScope) (s : CPU) : Prop where
  curve : Table (inputValue s)
  curveValid : (inputArea s true).Valid
  curveAligned : ((layout s).inputBase true).toNat % 8 = 0
  curveWork : (inputArea s true).Disjoint l.work
  curveStack : (inputArea s true).Disjoint (frame s)
  workWindow : ∀ b, RAMWindow (l.addr b) (l.area b).bytes
  curveWindow : RAMWindow (inputArea s true).base (inputArea s true).bytes
  curveRead : ∀ p, (inputArea s true).Contains p → s.mem.canRead p 1 = true
  noCode : ∀ p, l.work.Contains p ∨ (frame s).Contains p → ¬ (∃ i : Image, (i.region s).Contains p)
  noLiteral : ∀ p, l.work.Contains p ∨ (frame s).Contains p → ¬ constants s p
  mapped : Mapped s s
  placement : ∀ i : Image, ChunkCodePlacement i.bytes (i.address s) s.mem
  stackRAM : RAMWindow (frame s).base stackBytes
  exponent : Window (Crypto.BlsFp2Inverse.RISCV64.exponentArea (inverseBase s))
  pool : Window (Crypto.BlsFp2Inverse.RISCV64.poolArea (inverseBase s))
  addPool : Window (Crypto.BlsFp2Inverse.RISCV64.addArea (inverseBase s))
  negPool : Window (Crypto.BlsFp2Inverse.RISCV64.negArea (inverseBase s))
  one : Window (Crypto.BlsFp2Inverse.RISCV64.oneArea (inverseBase s))
  arithmetic : ∀ op, Window (arithmeticPool s op)
  arithmeticMatch : ∀ op, readLimbs s.mem (arithmeticPool s op).base = modulusWords
  arithmeticInverse : s.mem.read64 ((arithmeticPool s .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  readConstants : ∀ p, constants s p → s.mem.canRead p 1 = true
  exponentMatch : (readLimbs s.mem (Crypto.BlsFp2Inverse.RISCV64.exponentArea (inverseBase s)).base).value =
    EthLib.Cryptography.Bls.Fp.modulus - 2
  oneMatch : (readLimbs s.mem (Crypto.BlsFp2Inverse.RISCV64.oneArea (inverseBase s)).base).value =
    Crypto.BlsFpPow.montgomeryOne
  addMatch : readLimbs s.mem (Crypto.BlsFp2Inverse.RISCV64.addArea (inverseBase s)).base = modulusWords
  negMatch : readLimbs s.mem (Crypto.BlsFp2Inverse.RISCV64.negArea (inverseBase s)).base = modulusWords
  poolMatch : readLimbs s.mem (Crypto.BlsFp2Inverse.RISCV64.poolArea (inverseBase s)).base = modulusWords
  inverseMatch : s.mem.read64 ((Crypto.BlsFp2Inverse.RISCV64.poolArea (inverseBase s)).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  ambientIncludes : ∀ p, (scope s).protected p → sc.protected p
  ambientConstantReadOnly : ∀ p, constants s p → ¬sc.exclusive p
  permissions : ScopedPermissions sc s.mem

variable {l : Layout} {base : Address} {sc : BorrowScope} {s : CPU}

theorem supply (k : Fin 2) (h : Entry l base s) (p : Placement l base sc s)
    (op : s.reg 10 = l.addr (.xy k) ∧ s.reg 11 = l.addr (.q k))
    (data : Reduced s.mem (l.addr (.xy k)))
    : IsoCall.Setup l k base sc s where
  room := h.room.narrow (by decide : 1840 ≤ 2976)
  src := op.1
  dst := op.2
  data := data
  curve := p.curve
  curveValid := p.curveValid
  curveAligned := p.curveAligned
  curveWork := p.curveWork
  curveStack := p.curveStack
  workWindow := p.workWindow
  curveWindow := p.curveWindow
  workRead := fun p hit => h.bufferRead p (.inl hit)
  workWrite := fun p hit => h.bufferWrite p (.inl hit)
  curveRead := p.curveRead
  noCode := p.noCode
  noLiteral := p.noLiteral
  pc := h.pc
  mapped := p.mapped
  placement := p.placement
  returnAligned := h.link
  stackAligned := h.aligned
  stackRAM := p.stackRAM
  exponent := p.exponent
  pool := p.pool
  addPool := p.addPool
  negPool := p.negPool
  one := p.one
  arithmetic := p.arithmetic
  arithmeticMatch := p.arithmeticMatch
  arithmeticInverse := p.arithmeticInverse
  readStack := fun p hit => h.stackRead p (h.room.sub (by decide : 1840 ≤ 2976) hit)
  writeStack := fun p hit => h.stackWrite p (h.room.sub (by decide : 1840 ≤ 2976) hit)
  readConstants := p.readConstants
  exponentMatch := p.exponentMatch
  oneMatch := p.oneMatch
  addMatch := p.addMatch
  negMatch := p.negMatch
  poolMatch := p.poolMatch
  inverseMatch := p.inverseMatch
  ambientIncludes := p.ambientIncludes
  ambientConstantReadOnly := p.ambientConstantReadOnly
  permissions := p.permissions

theorem iso0 (h : Entry l base s) (p : Placement l base sc s)
    (op : Phase.Operands l (s.reg 10) (s.reg 11) (s.reg 12) .iso0)
    (data : Phase.Input l s.mem .iso0)
    : IsoCall.Setup l 0 base sc s := supply 0 h p op data

theorem iso1 (h : Entry l base s) (p : Placement l base sc s)
    (op : Phase.Operands l (s.reg 10) (s.reg 11) (s.reg 12) .iso1)
    (data : Phase.Input l s.mem .iso1)
    : IsoCall.Setup l 1 base sc s := supply 1 h p op data

end Iso

namespace Add

open Crypto.BlsG2Add.RISCV64
open Crypto.BlsG2Add (source projections generic x86DoubleDelta x86Calls riscvReturnFetchSuffix riscvInstructions)
open Crypto.RISCV64 (CPU Addr Memory Access)
open Crypto.Baseline (Region BorrowScope)
open Crypto.BlsFpNeg (modulusWords modulus)
open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

structure Placement (l : Layout) (base : BitVec 64) (s : CPU) : Prop where
  workRead : ∀ b, ReadWindow (l.area b) s.mem
  workWrite : ∀ b, WriteWindow (l.area b) s.mem
  placed : Placed s s
  poolValid : (poolRegion s).Valid
  codeValid : ∀ r, (extent s r).Valid
  arithmeticValid : ∀ op, (arithmeticPool s op).Valid
  stackArithmetic : ∀ op, (stackRegion s).Disjoint (arithmeticPool s op)
  workArithmetic : ∀ op, l.work.Disjoint (arithmeticPool s op)
  readArithmetic : ∀ op, ReadWindow (arithmeticPool s op) s.mem
  arithmeticModulus : ∀ op, readWords s.mem (arithmeticPool s op).base = modulusWords
  stackPool : (stackRegion s).Disjoint (poolRegion s)
  stackCode : ∀ r, (stackRegion s).Disjoint (extent s r)
  workPool : l.work.Disjoint (poolRegion s)
  workCode : ∀ r, l.work.Disjoint (extent s r)
  readStack : ReadWindow (stackRegion s) s.mem
  readPool : ReadWindow (poolRegion s) s.mem
  writeStack : WriteWindow (stackRegion s) s.mem
  oneValid : (oneRegion s).Valid
  readOne : ReadWindow (oneRegion s) s.mem
  stackOne : (stackRegion s).Disjoint (oneRegion s)
  workOne : l.work.Disjoint (oneRegion s)
  oneMatches : (readWords s.mem (oneRegion s).base).value = 2^384%modulus
  modulusMatches : readWords s.mem (poolRegion s).base = modulusWords
  inverseMatches : s.mem.read64 ((poolRegion s).base+48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  fetchSuffix : ∀ i, (fits : i < riscvReturnFetchSuffix.size) →
    s.mem.read8 (base + BitVec.ofNat 64 (byteLength riscvInstructions + i)) =
      riscvReturnFetchSuffix[i].toBitVec

variable {l : Layout} {base : BitVec 64} {s : CPU}

theorem add (h : Entry l base s) (p : Placement l base s)
    (op : Phase.Operands l (s.reg 10) (s.reg 11) (s.reg 12) .add)
    (data : Phase.Input l s.mem .add)
    : AddCall.Setup l base s := by
  unfold Phase.Operands at op
  exact {
    room := h.room.narrow (by decide : 2064 ≤ 2976)
    first := op.1
    second := op.2.1
    dst := op.2.2
    data := data
    workRead := p.workRead
    workWrite := p.workWrite
    pc := h.pc
    placed := p.placed
    poolValid := p.poolValid
    codeValid := p.codeValid
    arithmeticValid := p.arithmeticValid
    stackArithmetic := p.stackArithmetic
    workArithmetic := p.workArithmetic
    readArithmetic := p.readArithmetic
    arithmeticModulus := p.arithmeticModulus
    stackPool := p.stackPool
    stackCode := p.stackCode
    workPool := p.workPool
    workCode := p.workCode
    readStack := p.readStack
    readPool := p.readPool
    writeStack := p.writeStack
    stackAligned := h.aligned
    returnAligned := h.link
    oneValid := p.oneValid
    readOne := p.readOne
    stackOne := p.stackOne
    workOne := p.workOne
    oneMatches := p.oneMatches
    modulusMatches := p.modulusMatches
    inverseMatches := p.inverseMatches
    fetchSuffix := p.fetchSuffix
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

end Crypto.BlsHashToG2Point.RISCV64.Stages
