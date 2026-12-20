import Proofs.BlsFastAggregateVerifyCached.ARMAddLayout

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : State}

attribute [local irreducible] start checked


open EthLib.Cryptography.Bls (G1 Fp)
open Wrapper (hinted)
variable {fast : Bool}

variable {keys : KeyTable} {c d : Cache} {n i j : Nat} {tail : List Nat} {point : G1 Fp}

open Crypto.BlsG1Double (pointRegion onCurve)
open Crypto.BlsAggregateKeys (Operands exact_point)
open Crypto.BlsG1AddAffine (inputRegion)
open Crypto.BlsG1AddAffine.ARM64 (layout stackRegion)
open Crypto.BlsG1AddAffine.ARM64.Ambient (Call)
variable {q : G1 Fp} (v : Space l (stack a) msg dst) (hi : l.table.reads i)
  (curve : onCurve point) (ok : G1.keyValidatePoint (keys i) = .ok q)
  (z : Adding l msg base fast a n i j keys c point q s t)

open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG1AddAffine.ARM64 (ImagesLoaded imageRegion constantPool onePool)

/-- Linked code, literals, placement and memory permissions for the mixed addition. -/
structure AddImage (base : Address) (cpu : State) : Prop where
  code : ImagesLoaded base cpu
  codeValid : ∀ image, (imageRegion base image).Valid
  poolValid : ∀ op, (constantPool base op).Valid
  oneValid : (onePool base).Valid
  stackPool : ∀ op, (stackRegion cpu).Disjoint (constantPool base op)
  stackOne : (stackRegion cpu).Disjoint (onePool base)
  stackCode : ∀ image, (stackRegion cpu).Disjoint (imageRegion base image)
  outPool : ∀ op, (pointRegion (layout cpu).destination).Disjoint (constantPool base op)
  outOne : (pointRegion (layout cpu).destination).Disjoint (onePool base)
  outCode : ∀ image, (pointRegion (layout cpu).destination).Disjoint (imageRegion base image)
  readSource : ∀ second p, (inputRegion (layout cpu) second).Contains p → cpu.mem.canRead p 1 = true
  readPool : ∀ op p, (constantPool base op).Contains p → cpu.mem.canRead p 1 = true
  readOne : ∀ p, (onePool base).Contains p → cpu.mem.canRead p 1 = true
  readStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  writeOutput : ∀ p, (pointRegion (layout cpu).destination).Contains p → cpu.mem.canWrite p 1 = true
  modulusMatches : ∀ op, readWords cpu.mem (constantPool base op).base = modulusWords
  oneMatches : (readWords cpu.mem (onePool base).base).value = 2^384 % modulus
  inverseMatches : cpu.mem.read64 ((constantPool base .mul).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  alignedCode : base.toNat % 4 = 0

def adder (base : Address) := base + BitVec.ofInt 64 CallSite.add.delta

include v z hi curve ok in
theorem add_call (aligned : a.spAligned = true) (code : base.toNat % 4 = 0)
    (site : AddImage (adder base) t) :
    ∃ c : Call (adder base), c.cpu = t := by
  have data := add_operands curve ok z
  have areas := add_layout v hi z

  have sp : t.spAligned = true := by
    apply beq_iff_eq.mpr
    rw [z.entry.stack,z.resident.sp]
    exact BlsG1Double.ARM64.aligned_sub _ 384#64 (beq_iff_eq.mp aligned) (by decide)
  have link : (t.readReg64 .lr).toNat % 4 = 0 := by
    rw [z.entry.link,BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64),Nat.add_mod,code]
    rfl
  exact ⟨{
    cpu := t
    pc := z.entry.pc
    live := z.entry.live.trans z.resident.live
    code := site.code
    codeValid := site.codeValid
    poolValid := site.poolValid
    oneValid := site.oneValid
    stackValid := areas.valid
    sourceValid := areas.inputs
    outputValid := areas.output
    disjoint := areas.disjoint
    stackSource := areas.stackSource
    stackOutput := areas.stackOutput
    stackPool := site.stackPool
    stackOne := site.stackOne
    stackCode := site.stackCode
    outPool := site.outPool
    outOne := site.outOne
    outCode := site.outCode
    readSource := site.readSource
    readPool := site.readPool
    readOne := site.readOne
    readStack := site.readStack
    writeStack := site.writeStack
    writeOutput := site.writeOutput
    aligned := sp
    alignedReturn := link
    alignedSource := areas.alignedSource
    alignedOutput := areas.alignedOutput
    canonical := data.bounded
    modulusMatches := site.modulusMatches
    oneMatches := site.oneMatches
    inverseMatches := site.inverseMatches
    alignedCode := site.alignedCode
    curveFirst := data.curves.1
    curveSecond := data.curves.2
  },rfl⟩

#print axioms add_call

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
