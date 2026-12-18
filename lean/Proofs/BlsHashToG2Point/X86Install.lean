import Proofs.BlsHashToG2Point.ClearSpace
import Proofs.BlsHashToG2Point.Operands
import Proofs.BlsHashToG2Point.X86FieldSetup
import Proofs.BlsHashToG2Point.X86SwuSetup
import Proofs.BlsHashToG2Point.X86IsoSetup
import Proofs.BlsHashToG2Point.X86AddSetup

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.X86_64.Stages

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)

structure Entry (l : Layout) (base : BitVec 64) (auth : Authority) (s : Cpu) : Prop where
  room : Room l (s.regs.get .rsp) 2744
  pc : s.rip = base
  aligned : (s.regs.get .rsp).toNat % 16 = 8
  link : X86.canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  live : s.ms = none
  bufferRead : ∀ p, l.buffer p → X86.canonical p = true ∧ auth.readable p
  bufferWrite : ∀ p, l.buffer p → X86.canonical p = true ∧ auth.writable p
  stackRead : ∀ p, (HMACSHA256.stackRegion (s.regs.get .rsp) 2744).Contains p → X86.canonical p = true ∧ auth.readable p
  stackWrite : ∀ p, (HMACSHA256.stackRegion (s.regs.get .rsp) 2744).Contains p → X86.canonical p = true ∧ auth.writable p

namespace Field

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFpFromBytes64 (radixSquared radixCubed)
open Crypto.BlsFpFromBytes64.X86_64

structure Placement (l : Layout) (profile : Profile) (auth : Authority) (base : BitVec 64) (s : Cpu) : Prop where
  workCode : ∀ i, l.work.Disjoint (imageRegion profile base i)
  workTable : ∀ i, l.work.Disjoint (tableRegion base i profile)
  stackCode : ∀ i, (stack s).Disjoint (imageRegion profile base i)
  stackTable : ∀ i, (stack s).Disjoint (tableRegion base i profile)
  linkRead : CanRead (link s) auth
  linkValid : (link s).Valid
  stackLink : (stack s).Disjoint (link s)
  linkApart : l.work.Disjoint (link s)
  loaded : ∀ (i : BlsFpFromBytes64.X86_64.Image), Crypto.X86_64.FieldReplay.loaded (i.bytes profile) (i.address base) s
  imageRights : ∀ i p, (imageRegion profile base i).Contains p →
    canonical p = true ∧ auth.executable p
  codeValid : ∀ i, (imageRegion profile base i).Valid
  tableValid : ∀ t, (tableRegion base t profile).Valid
  readTable : ∀ t, CanRead (tableRegion base t profile) auth
  mulModulus : readWords (byteView s.mem) (tableRegion base .mulModulus profile).base = Crypto.BlsFpNeg.modulusWords
  mulInverse : s.mem.readSize .q ((tableRegion base .mulModulus profile).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  addModulus : readWords (byteView s.mem) (tableRegion base .addModulus).base = Crypto.BlsFpNeg.modulusWords
  squaredValue : (readWords (byteView s.mem) (tableRegion base .radixSquared).base).value = radixSquared
  cubedValue : (readWords (byteView s.mem) (tableRegion base .radixCubed).base).value = radixCubed

variable {l : Layout} {profile : Profile} {auth : Authority} {base : BitVec 64} {s : Cpu}

theorem supply (k : Fin 4) (h : Entry l base auth s) (p : Placement l profile auth base s)
    (op : s.regs.get .rdi = l.addr (.chunk k) ∧ s.regs.get .rsi = l.addr (.limb k))
    : Convert.Setup l k profile auth base s where
  room := h.room.narrow (by decide : 264 ≤ 2744)
  src := by change (⟨s.regs.get .rdi,64⟩ : Crypto.Baseline.Region) = _; rw [op.1]; rfl
  dst := by change (⟨s.regs.get .rsi,48⟩ : Crypto.Baseline.Region) = _; rw [op.2]; rfl
  workCode := p.workCode
  workTable := p.workTable
  stackCode := p.stackCode
  stackTable := p.stackTable
  workRead := fun p hit => h.bufferRead p (.inl hit)
  workWrite := fun p hit => h.bufferWrite p (.inl hit)
  stackRead := fun p hit => h.stackRead p (h.room.sub (by decide : 264 ≤ 2744) hit)
  stackWrite := fun p hit => h.stackWrite p (h.room.sub (by decide : 264 ≤ 2744) hit)
  linkRead := p.linkRead
  linkValid := p.linkValid
  stackLink := p.stackLink
  linkApart := p.linkApart
  pc := h.pc
  live := h.live
  loaded := p.loaded
  imageRights := p.imageRights
  codeValid := p.codeValid
  tableValid := p.tableValid
  readTable := p.readTable
  stackAligned := h.aligned
  returnCanonical := h.link
  mulModulus := p.mulModulus
  mulInverse := p.mulInverse
  addModulus := p.addModulus
  squaredValue := p.squaredValue
  cubedValue := p.cubedValue

theorem field0 (h : Entry l base auth s) (p : Placement l profile auth base s)
    (op : Phase.Operands l (s.regs.get .rdi) (s.regs.get .rsi) (s.regs.get .rdx) .field0)
    : Convert.Setup l 0 profile auth base s := supply 0 h p op

theorem field1 (h : Entry l base auth s) (p : Placement l profile auth base s)
    (op : Phase.Operands l (s.regs.get .rdi) (s.regs.get .rsi) (s.regs.get .rdx) .field1)
    : Convert.Setup l 1 profile auth base s := supply 1 h p op

theorem field2 (h : Entry l base auth s) (p : Placement l profile auth base s)
    (op : Phase.Operands l (s.regs.get .rdi) (s.regs.get .rsi) (s.regs.get .rdx) .field2)
    : Convert.Setup l 2 profile auth base s := supply 2 h p op

theorem field3 (h : Entry l base auth s) (p : Placement l profile auth base s)
    (op : Phase.Operands l (s.regs.get .rdi) (s.regs.get .rsi) (s.regs.get .rdx) .field3)
    : Convert.Setup l 3 profile auth base s := supply 3 h p op

end Field

namespace Swu

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.BlsG2Uncompress.X86_64 (SquareRoom MulRoom NegRoom)
open Crypto.BlsFp6Mul (fromFp2 reduced)
open Crypto.BlsSimpleSwu (encoded_reduced)
open Crypto.BlsSimpleSwu.X86_64
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

structure Placement (l : Layout) (fast : Bool) (base : Val) (auth : Authority) (s : Cpu) : Prop where
  table : (layout s).tableArea.Valid
  frameTable : (frame s).Disjoint (layout s).tableArea
  linkWork : (incoming s).Disjoint l.work
  image : Crypto.X86_64.FieldReplay.loaded (instructions fast) base s
  code : CodeAuthority (instructions fast) base auth
  push : LinkAccess auth (BlsSimpleSwu.X86_64.source base .squareU s)
  target : ∀ site : CallSite, X86.canonical (site.target fast base) = true
  link : ∀ site : CallSite, X86.canonical (base + BitVec.ofNat 64 (site.offset + 5)) = true
  pushes : ∀ i < 6, ∀ p, Crypto.X86_64.DataByte
    ⟨true, s.regs.get .rsp - BitVec.ofNat 64 (8 * (i + 1)), 8⟩ p →
    canonical p = true ∧ auth.writable p
  scanRead : ScanReads auth (BlsSimpleSwu.X86_64.source base .denom s)
  normal : canonical (base + 285#64) = true
  constants : ∀ i : Fin 3, value s s (.coeff i) = coefficient i
  squares : ∀ op : Square, SquareRoom fast auth (slots fast base op.site s)
  products : ∀ op : Times, MulRoom fast auth (slots fast base op.site s)
  sum : AddRoom fast (CallSite.denom.target fast base) auth (slots fast base .denom s)
  skipTarget : X86.canonical (base + 427#64) = true
  inversions : ∀ op : Inversion,
    InvRoom fast (op.site.target fast base) auth (slots fast base op.site s)
  negative : ∀ op : Negation, NegRoom auth (slots fast base op.site s)
  addition : ScalarRoom (CallSite.plusOne.target fast base) auth (slots fast base .plusOne s)
  grants : ∀ point, CopyAccess point auth (BlsSimpleSwu.X86_64.source base .denom s)
  curves : ∀ b : Bool, @CurveRoom ⟨fast⟩ ((curveSite b).target fast base)
    auth (slots fast base (curveSite b) s)
  roots : ∀ b : Bool, @BlsG2Uncompress.X86_64.RootRoom ⟨fast⟩ ((rootSite b).target fast base)
    auth (slots fast base (rootSite b) s)
  statusTarget : ∀ b, X86.canonical (base + statusDestination b) = true
  signs : ∀ y : Bool, signRoom fast (CallSite.signU.target fast base) auth (slots fast base (signSite y) s)
  signReads : SignReads auth (BlsSimpleSwu.X86_64.source base .denom s)
  successPC : X86.canonical (base + 1159#64) = true
  linkValid : (incoming s).Valid
  linkFrame : (incoming s).Disjoint (frame s)
  pops : ∀ i ≤ 6, ∀ p, Crypto.X86_64.DataByte
    ⟨false, workingStack s + 888#64 + BitVec.ofNat 64 (8 * i), 8⟩ p →
    X86.canonical p = true ∧ auth.readable p

variable {l : Layout} {fast : Bool} {base : Val} {auth : Authority} {s : Cpu}

theorem supply (k : Fin 2) (h : Entry l base auth s) (p : Placement l fast base auth s)
    (op : s.regs.get .rdi = l.addr (.xy k) ∧ s.regs.get .rsi = l.addr (.u k))
    (data : l.ready (byteView s.mem) k)
    : MapCall.Setup l k fast base auth s where
  room := h.room.narrow (by decide : 2360 ≤ 2744)
  src := op.2
  dst := op.1
  data := data
  table := p.table
  frameTable := p.frameTable
  linkWork := p.linkWork
  writable := fun p hit => (h.bufferWrite p (.inl hit)).2
  stackWrite := fun p hit => (h.stackWrite p (h.room.sub (by decide : 2360 ≤ 2744) hit)).2
  image := p.image
  code := p.code
  push := p.push
  target := p.target
  link := p.link
  pc := h.pc
  live := h.live
  pushes := p.pushes
  scanRead := p.scanRead
  normal := p.normal
  constants := p.constants
  squares := p.squares
  products := p.products
  sum := p.sum
  skipTarget := p.skipTarget
  inversions := p.inversions
  negative := p.negative
  addition := p.addition
  grants := p.grants
  curves := p.curves
  roots := p.roots
  statusTarget := p.statusTarget
  signs := p.signs
  signReads := p.signReads
  successPC := p.successPC
  linkValid := p.linkValid
  linkFrame := p.linkFrame
  returnPC := h.link
  pops := p.pops

theorem swu0 (h : Entry l base auth s) (p : Placement l fast base auth s)
    (op : Phase.Operands l (s.regs.get .rdi) (s.regs.get .rsi) (s.regs.get .rdx) .swu0)
    (data : Phase.Input l (byteView s.mem) .swu0)
    : MapCall.Setup l 0 fast base auth s := supply 0 h p op data

theorem swu1 (h : Entry l base auth s) (p : Placement l fast base auth s)
    (op : Phase.Operands l (s.regs.get .rdi) (s.regs.get .rsi) (s.regs.get .rdx) .swu1)
    (data : Phase.Input l (byteView s.mem) .swu1)
    : MapCall.Setup l 1 fast base auth s := supply 1 h p op data

end Swu

namespace Iso

open Crypto.BlsIsoMapG2.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView Environment ReportedAccess platformState savedReg)
open Crypto.X86_64.FieldReplay (loaded ScheduledExecution)
open Crypto.X86_64.Linked (Family LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFp6Mul.X86_64 (Subset permits_weaken field_weaken)
open Crypto.Keccak256 (byteLength)

open Crypto.BlsIsoMapG2.X86_64.Ambient (Call)
open Crypto.X86_64 (byteView_read64)
open Crypto.BlsFpNeg.ARM64 (readWords)
variable [BlsIsoMapG2.X86_64.FeatureProfile]

structure Placement (l : Layout) (base : Address) (auth : Authority) (s : Cpu) : Prop where
  curve : Table (inputValue s)
  curveValid : (inputArea s true).Valid
  curveAligned : ((layout s).inputBase true).toNat % 8 = 0
  curveWork : (inputArea s true).Disjoint l.work
  curveStack : (inputArea s true).Disjoint (frame s)
  curveRead : Read (inputArea s true) auth
  linkWork : (incoming s).Disjoint l.work
  linkStack : (incoming s).Disjoint (frame s)
  noCode : ∀ p, l.work.Contains p ∨ (frame s).Contains p → ¬ (∃ i : BlsIsoMapG2.X86_64.Image, (i.region s).Contains p)
  noLiteral : ∀ p, l.work.Contains p ∨ (frame s).Contains p → ¬ constants s p
  codeLoaded : ∀ i : BlsIsoMapG2.X86_64.Image, loaded i.bytes (i.address s) s
  executeCode : ∀ i : BlsIsoMapG2.X86_64.Image, ∀ j < byteLength i.bytes,
    canonical (i.address s + BitVec.ofNat 64 j) = true ∧ auth.executable (i.address s + BitVec.ofNat 64 j)
  codeValid : ∀ i : BlsIsoMapG2.X86_64.Image, (i.region s).Valid
  incomingValid : (incoming s).Valid
  addValid : (Crypto.BlsFp2Inverse.X86_64.addPool hasADX (inverseBase s)).Valid
  negValid : (Crypto.BlsFp2Inverse.X86_64.negPool hasADX (inverseBase s)).Valid
  poolValid : (Crypto.BlsFp2Inverse.X86_64.pool hasADX (inverseBase s)).Valid
  exponentValid : (Crypto.BlsFp2Inverse.X86_64.exponentArea hasADX (inverseBase s)).Valid
  oneValid : (Crypto.BlsFp2Inverse.X86_64.oneArea hasADX (inverseBase s)).Valid
  poolAligned : (Crypto.BlsFp2Inverse.X86_64.pool hasADX (inverseBase s)).base.toNat % 8 = 0
  exponentAligned : (Crypto.BlsFp2Inverse.X86_64.exponentArea hasADX (inverseBase s)).base.toNat % 8 = 0
  arithmeticValid : ∀ op, (arithmeticPool s op).Valid
  arithmeticMatch : ∀ op, readLimbs s.mem (arithmeticPool s op).base = modulusWords
  arithmeticInverse : s.mem.readSize .q ((arithmeticPool s .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  canonicalTarget : ∀ stage ∈ stages, canonical (callee stage.1 base) = true
  canonicalLink : ∀ stage ∈ stages, canonical (resume stage.2 base) = true
  readIncoming : Read (incoming s) auth
  readConstants : ∀ p, constants s p → canonical p = true ∧ auth.readable p
  exponentMatch : (readLimbs s.mem (Crypto.BlsFp2Inverse.X86_64.exponentArea hasADX (inverseBase s)).base).value =
    EthLib.Cryptography.Bls.Fp.modulus - 2
  oneMatch : (readLimbs s.mem (Crypto.BlsFp2Inverse.X86_64.oneArea hasADX (inverseBase s)).base).value =
    Crypto.BlsFpPow.montgomeryOne
  addMatch : readLimbs s.mem (Crypto.BlsFp2Inverse.X86_64.addPool hasADX (inverseBase s)).base = modulusWords
  negMatch : readLimbs s.mem (Crypto.BlsFp2Inverse.X86_64.negPool hasADX (inverseBase s)).base = modulusWords
  poolMatch : readLimbs s.mem (Crypto.BlsFp2Inverse.X86_64.pool hasADX (inverseBase s)).base = modulusWords
  inverseMatch : s.mem.readSize .q ((Crypto.BlsFp2Inverse.X86_64.pool hasADX (inverseBase s)).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

variable {l : Layout} {base : Address} {auth : Authority} {s : Cpu}

theorem supply (k : Fin 2) (h : Entry l base auth s) (p : Placement l base auth s)
    (op : s.regs.get .rdi = l.addr (.xy k) ∧ s.regs.get .rsi = l.addr (.q k))
    (data : Reduced (byteView s.mem) (l.addr (.xy k)))
    : IsoCall.Setup l k base auth s where
  room := h.room.narrow (by decide : 1704 ≤ 2744)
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
  linkWork := p.linkWork
  linkStack := p.linkStack
  noCode := p.noCode
  noLiteral := p.noLiteral
  pc := h.pc
  live := h.live
  codeLoaded := p.codeLoaded
  executeCode := p.executeCode
  codeValid := p.codeValid
  stackAligned := h.aligned
  incomingValid := p.incomingValid
  addValid := p.addValid
  negValid := p.negValid
  poolValid := p.poolValid
  exponentValid := p.exponentValid
  oneValid := p.oneValid
  poolAligned := p.poolAligned
  exponentAligned := p.exponentAligned
  arithmeticValid := p.arithmeticValid
  arithmeticMatch := p.arithmeticMatch
  arithmeticInverse := p.arithmeticInverse
  canonicalTarget := p.canonicalTarget
  canonicalLink := p.canonicalLink
  returnCanonical := h.link
  readStack := fun p hit => h.stackRead p (h.room.sub (by decide : 1704 ≤ 2744) hit)
  writeStack := fun p hit => h.stackWrite p (h.room.sub (by decide : 1704 ≤ 2744) hit)
  readIncoming := p.readIncoming
  readConstants := p.readConstants
  exponentMatch := p.exponentMatch
  oneMatch := p.oneMatch
  addMatch := p.addMatch
  negMatch := p.negMatch
  poolMatch := p.poolMatch
  inverseMatch := p.inverseMatch

theorem iso0 (h : Entry l base auth s) (p : Placement l base auth s)
    (op : Phase.Operands l (s.regs.get .rdi) (s.regs.get .rsi) (s.regs.get .rdx) .iso0)
    (data : Phase.Input l (byteView s.mem) .iso0)
    : IsoCall.Setup l 0 base auth s := supply 0 h p op data

theorem iso1 (h : Entry l base auth s) (p : Placement l base auth s)
    (op : Phase.Operands l (s.regs.get .rdi) (s.regs.get .rsi) (s.regs.get .rdx) .iso1)
    (data : Phase.Input l (byteView s.mem) .iso1)
    : IsoCall.Setup l 1 base auth s := supply 1 h p op data

end Iso

namespace Add

open Crypto.BlsG2Add.X86_64
open Crypto.BlsG2Add (source projections generic x86DoubleDelta x86Calls riscvReturnFetchSuffix riscvInstructions)
open X86 Crypto.Baseline
open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsFp6Mul (reduced)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFpNeg (modulusWords modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.X86_64 (byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (CodeAuthority)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.Keccak256 (byteLength)

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

structure Placement (l : Layout) (base : BitVec 64) (auth : Authority) (s : Cpu) : Prop where
  code : ∀ r : BlsG2Add.X86_64.Image, loaded r.bytes (r.addr s) s
  codeExtent : ∀ r, (imageRegion s r).Valid
  executeCode : ∀ r : BlsG2Add.X86_64.Image, ∀ i < byteLength r.bytes,
    canonical (r.addr s + BitVec.ofNat 64 i) = true ∧ auth.executable (r.addr s + BitVec.ofNat 64 i)
  poolValid : (poolRegion base).Valid
  linkValid : (linkRegion s).Valid
  arithmeticValid : ∀ op, (arithmeticPool base op).Valid
  stackArithmetic : ∀ op, (stackRegion s).Disjoint (arithmeticPool base op)
  workArithmetic : ∀ op, l.work.Disjoint (arithmeticPool base op)
  readArithmetic : ∀ op, CanRead (arithmeticPool base op) auth
  arithmeticModulus : ∀ op, readWords (byteView s.mem) (arithmeticPool base op).base = modulusWords
  stackLink : (stackRegion s).Disjoint (linkRegion s)
  stackPool : (stackRegion s).Disjoint (poolRegion base)
  stackCode : ∀ r, (stackRegion s).Disjoint (imageRegion s r)
  workLink : l.work.Disjoint (linkRegion s)
  workPool : l.work.Disjoint (poolRegion base)
  workCode : ∀ r, l.work.Disjoint (imageRegion s r)
  readPool : CanRead (poolRegion base) auth
  readLink : CanRead (linkRegion s) auth
  calleeCanonical : ∀ stage ∈ projections ++ generic, canonical (calleeAddress base stage) = true
  doubleCanonical : canonical (base + BitVec.ofInt 64 x86DoubleDelta) = true
  doubleReturnCanonical : canonical (base+1260#64) = true
  resumeCanonical : ∀ offset ∈ x86Calls, canonical (resume base offset) = true
  modulusMatches : readWords (byteView s.mem) (poolRegion base).base = modulusWords
  inverseMatches : s.mem.readSize .q ((poolRegion base).base+48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  oneValid : (oneRegion base).Valid
  readOne : CanRead (oneRegion base) auth
  stackOne : (stackRegion s).Disjoint (oneRegion base)
  workOne : l.work.Disjoint (oneRegion base)
  oneMatches : (readWords (byteView s.mem) (oneRegion base).base).value = 2^384%modulus

variable {l : Layout} {base : BitVec 64} {auth : Authority} {s : Cpu}

theorem add (h : Entry l base auth s) (p : Placement l base auth s)
    (op : Phase.Operands l (s.regs.get .rdi) (s.regs.get .rsi) (s.regs.get .rdx) .add)
    (data : Phase.Input l (byteView s.mem) .add)
    : AddCall.Setup l base auth s := by
  unfold Phase.Operands at op
  exact {
    room := h.room.narrow (by decide : 1976 ≤ 2744)
    first := op.1
    second := op.2.1
    dst := op.2.2
    data := data
    workRead := fun p hit => h.bufferRead p (.inl hit)
    workWrite := fun p hit => h.bufferWrite p (.inl hit)
    pc := h.pc
    live := h.live
    code := p.code
    codeExtent := p.codeExtent
    executeCode := p.executeCode
    poolValid := p.poolValid
    linkValid := p.linkValid
    arithmeticValid := p.arithmeticValid
    stackArithmetic := p.stackArithmetic
    workArithmetic := p.workArithmetic
    readArithmetic := p.readArithmetic
    arithmeticModulus := p.arithmeticModulus
    stackLink := p.stackLink
    stackPool := p.stackPool
    stackCode := p.stackCode
    workLink := p.workLink
    workPool := p.workPool
    workCode := p.workCode
    readStack := fun p hit => h.stackRead p (h.room.sub (by decide : 1976 ≤ 2744) hit)
    readPool := p.readPool
    readLink := p.readLink
    writeStack := fun p hit => h.stackWrite p (h.room.sub (by decide : 1976 ≤ 2744) hit)
    alignedStack := h.aligned
    returnCanonical := h.link
    calleeCanonical := p.calleeCanonical
    doubleCanonical := p.doubleCanonical
    doubleReturnCanonical := p.doubleReturnCanonical
    resumeCanonical := p.resumeCanonical
    modulusMatches := p.modulusMatches
    inverseMatches := p.inverseMatches
    oneValid := p.oneValid
    readOne := p.readOne
    stackOne := p.stackOne
    workOne := p.workOne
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

end Crypto.BlsHashToG2Point.X86_64.Stages
