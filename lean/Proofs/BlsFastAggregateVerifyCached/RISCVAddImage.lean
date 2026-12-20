import Proofs.BlsFastAggregateVerifyCached.RISCVAddLayout

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : CPU}

attribute [local irreducible] start checked


open EthLib.Cryptography.Bls (G1 Fp)
variable {keys : KeyTable} {c d : Cache} {n i j : Nat} {tail : List Nat} {point : G1 Fp}

open Crypto.BlsG1Double (pointRegion onCurve)
open Crypto.BlsAggregateKeys (Operands exact_point)
open Crypto.BlsG1AddAffine (inputRegion)
open Crypto.BlsG1AddAffine.RISCV64 (layout stackRegion)
open Crypto.BlsG1AddAffine.RISCV64.Ambient (Call)
variable {q : G1 Fp} (v : Space l (stack a) msg dst) (hi : l.table.reads i)
  (curve : onCurve point) (ok : G1.keyValidatePoint (keys i) = .ok q)
  (z : Adding l msg base a n i j keys c point q s t)

open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG1AddAffine.RISCV64 (Placed ReadWindow WriteWindow poolRegion oneRegion extent)

/-- Linked code, literals, placement and memory permissions for the mixed addition. -/
structure AddImage (base : Address) (cpu : CPU) : Prop where
  placed : Placed cpu cpu
  poolValid : ∀ op, (poolRegion cpu op).Valid
  oneValid : (oneRegion cpu).Valid
  codeValid : ∀ r, (extent cpu r).Valid
  stackPool : ∀ op, (stackRegion cpu).Disjoint (poolRegion cpu op)
  stackOne : (stackRegion cpu).Disjoint (oneRegion cpu)
  stackCode : ∀ r, (stackRegion cpu).Disjoint (extent cpu r)
  outPool : ∀ op, (pointRegion (layout cpu).destination).Disjoint (poolRegion cpu op)
  outOne : (pointRegion (layout cpu).destination).Disjoint (oneRegion cpu)
  outCode : ∀ r, (pointRegion (layout cpu).destination).Disjoint (extent cpu r)
  readSource : ∀ second, ReadWindow (inputRegion (layout cpu) second) cpu.mem
  readStack : ReadWindow (stackRegion cpu) cpu.mem
  readPool : ∀ op, ReadWindow (poolRegion cpu op) cpu.mem
  readOne : ReadWindow (oneRegion cpu) cpu.mem
  writeStack : WriteWindow (stackRegion cpu) cpu.mem
  writeOutput : WriteWindow (pointRegion (layout cpu).destination) cpu.mem
  oneMatches : (readWords cpu.mem (oneRegion cpu).base).value = 2^384 % modulus
  modulusMatches : ∀ op, readWords cpu.mem (poolRegion cpu op).base = modulusWords
  inverseMatches : cpu.mem.read64 ((poolRegion cpu .mul).base+48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

def adder (base : Address) := base + BitVec.ofInt 64 CallSite.add.delta


theorem add_from_memory {u : CPU} (pc : u.pc = adder base)
    (sp : (u.reg 2).toNat % 16 = 0) (link : (u.reg 1).toNat % 2 = 0)
    (areas : AddLayout l (stack a) i (layout u) (stackRegion u))
    (data : Operands (layout u) (memory u) point (keys i) q)
    (site : AddImage (adder base) u) :
    ∃ c : Call (adder base), c.cpu = u := by
  exact ⟨{
    cpu := u
    pc := pc
    placed := site.placed
    sourceValid := areas.inputs
    outputValid := areas.output
    stackValid := areas.valid
    poolValid := site.poolValid
    oneValid := site.oneValid
    codeValid := site.codeValid
    stackSource := areas.stackSource
    stackOutput := areas.stackOutput
    stackPool := site.stackPool
    stackOne := site.stackOne
    stackCode := site.stackCode
    outPool := site.outPool
    outOne := site.outOne
    outCode := site.outCode
    disjoint := areas.disjoint
    readSource := site.readSource
    readStack := site.readStack
    readPool := site.readPool
    readOne := site.readOne
    writeStack := site.writeStack
    writeOutput := site.writeOutput
    stackAligned := sp
    returnAligned := link
    sourceAligned := areas.alignedSource
    outputAligned := areas.alignedOutput
    canonical := data.bounded
    oneMatches := site.oneMatches
    modulusMatches := site.modulusMatches
    inverseMatches := site.inverseMatches
    curveFirst := data.curves.1
    curveSecond := data.curves.2
  },rfl⟩

#print axioms add_from_memory

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
