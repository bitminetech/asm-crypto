import Proofs.BlsFastAggregateVerifyCached.X86ADXAddLayout
import Proofs.BlsFastAggregateVerifyCached.X86ChildReturn

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : Cpu} {fast : Bool} {auth right : Authority}

attribute [local irreducible] start checked


namespace ADX

open EthLib.Cryptography.Bls (G1 Fp)
open Crypto.BlsXmd.X86_64 (rd Granted record)

variable {keys : KeyTable} {c d : Cache} {n i j : Nat} {tail : List Nat} {point : G1 Fp}

open Crypto.BlsG1Double (pointRegion onCurve)
open Crypto.BlsAggregateKeys (Operands exact_point)
open Crypto.BlsG1AddAffine (inputRegion)
open Crypto.BlsG1AddAffine.X86_64.ADX (layout stackRegion)
open Crypto.BlsG1AddAffine.X86_64.ADX.Ambient (Call)
variable {q : G1 Fp} (v : Space l (stack a) msg dst) (hi : l.table.reads i)
  (curve : onCurve point) (ok : G1.keyValidatePoint (keys i) = .ok q)
  (z : Adding l msg base true a n i j keys c point q s t)

open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG1AddAffine.X86_64.ADX (CanRead CanWrite imageRegion poolRegion oneRegion linkRegion callee resume)
open Crypto.BlsG1AddAffine (projectionStages genericStages x86ADXCalls)

/-- Linked code, literals, placement and memory permissions for the mixed addition. -/
structure AddImage (base : Address) (authority : Authority) (cpu : Cpu) : Prop where
  code : ∀ r : Crypto.BlsG1AddAffine.X86_64.ADX.Image, loaded r.bytes (r.address base) cpu
  codeExtent : ∀ r, (imageRegion base r).Valid
  codeExecutable : ∀ (r : Crypto.BlsG1AddAffine.X86_64.ADX.Image) j, j < byteLength r.bytes →
    canonical (r.address base + BitVec.ofNat 64 j) = true ∧ authority.executable (r.address base + BitVec.ofNat 64 j)
  poolValid : ∀ op, (poolRegion base op).Valid
  oneValid : (oneRegion base).Valid
  stackPool : ∀ op, (stackRegion cpu).Disjoint (poolRegion base op)
  stackOne : (stackRegion cpu).Disjoint (oneRegion base)
  stackCode : ∀ r, (stackRegion cpu).Disjoint (imageRegion base r)
  outPool : ∀ op, (pointRegion (layout cpu).destination).Disjoint (poolRegion base op)
  outOne : (pointRegion (layout cpu).destination).Disjoint (oneRegion base)
  outCode : ∀ r, (pointRegion (layout cpu).destination).Disjoint (imageRegion base r)
  readSource : ∀ second, CanRead (inputRegion (layout cpu) second) authority
  readStack : CanRead (stackRegion cpu) authority
  readPool : ∀ op, CanRead (poolRegion base op) authority
  readOne : CanRead (oneRegion base) authority
  readLink : CanRead (linkRegion cpu) authority
  writeStack : CanWrite (stackRegion cpu) authority
  writeOutput : CanWrite (pointRegion (layout cpu).destination) authority
  calleeCanonical : ∀ stage ∈ projectionStages ++ genericStages, canonical (callee base stage) = true
  resumeCanonical : ∀ offset ∈ Crypto.BlsG1AddAffine.x86ADXCalls, canonical (resume base offset) = true
  oneMatches : (readWords (byteView cpu.mem) (oneRegion base).base).value = 2^384 % modulus
  doubleCanonical : canonical (Crypto.BlsG1AddAffine.X86_64.ADX.Image.double.address base) = true
  doubleResume : canonical (resume base 0x285) = true
  modulusMatches : ∀ op, readWords (byteView cpu.mem) (poolRegion base op).base = modulusWords
  inverseMatches : cpu.mem.readSize .q ((poolRegion base .mul).base+48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

def adder (base : Address) := CallSite.add.target true base

include v z hi curve ok in
theorem add_call (aligned : (a.regs.get .rsp).toNat % 16 = 8) (link : canonical (base+882#64) = true)
    (site : AddImage (adder base) auth t) :
    ∃ c : Call (adder base), c.cpu = t ∧ c.authority = auth := by
  have data := add_operands curve ok z
  have areas := add_layout v hi z

  have sp : (t.regs.get .rsp).toNat % 16 = 8 := by
    rw [z.childStack]
    have room : 4152 ≤ (a.regs.get .rsp).toNat := v.room
    change (a.regs.get .rsp - 376#64 - 8#64).toNat % 16 = 8
    rw [BitVec.sub_sub,BitVec.toNat_sub_of_le (by change 384 ≤ (a.regs.get .rsp).toNat;omega)]
    change ((a.regs.get .rsp).toNat - 384) % 16 = 8
    omega
  exact ⟨{
    cpu := t
    authority := auth
    pc := z.entry.pc
    live := z.entry.live
    code := site.code
    codeExtent := site.codeExtent
    codeExecutable := site.codeExecutable
    sourceValid := areas.inputs
    outputValid := areas.output
    stackValid := areas.valid
    poolValid := site.poolValid
    oneValid := site.oneValid
    linkValid := link_valid v z
    stackSource := areas.stackSource
    stackOutput := areas.stackOutput
    stackLink := stack_link v z
    stackPool := site.stackPool
    stackOne := site.stackOne
    stackCode := site.stackCode
    outLink := output_link v z
    outPool := site.outPool
    outOne := site.outOne
    outCode := site.outCode
    disjoint := areas.disjoint
    readSource := site.readSource
    readStack := site.readStack
    readPool := site.readPool
    readOne := site.readOne
    readLink := site.readLink
    writeStack := site.writeStack
    writeOutput := site.writeOutput
    alignedSource := areas.alignedSource
    alignedOutput := areas.alignedOutput
    alignedStack := sp
    returnCanonical := by change canonical (t.mem.readSize .q (t.regs.get .rsp)) = true;rw [entered_link z.entry];exact link
    calleeCanonical := site.calleeCanonical
    resumeCanonical := site.resumeCanonical
    canonicalInput := data.bounded
    oneMatches := site.oneMatches
    doubleCanonical := site.doubleCanonical
    doubleResume := site.doubleResume
    modulusMatches := site.modulusMatches
    inverseMatches := site.inverseMatches
    curveFirst := data.curves.1
    curveSecond := data.curves.2
  },rfl,rfl⟩

end ADX

#print axioms ADX.add_call

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
