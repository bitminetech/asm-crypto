import Proofs.BlsG2Mul.X86StandardFamily
import Proofs.BlsG2Mul.Memory
import Proofs.BlsG2Add.Representation
import Proofs.BlsG2Double.X86Resources

set_option autoImplicit false
set_option maxRecDepth 13000

namespace Crypto.BlsG2Mul.Standard.X86_64

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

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

def point (s : Cpu) := s.regs.get .rdi
def scalarPtr (s : Cpu) := s.regs.get .rsi
def output (s : Cpu) := s.regs.get .rdx
def scalarRegion (s : Cpu) : Region := ⟨scalarPtr s,32⟩
def stackRegion (s : Cpu) : Region := ⟨s.regs.get .rsp-2616#64,2616⟩
def work (s : Cpu) := s.regs.get .rsp-632#64
def childStack (s : Cpu) := slice (stackRegion s) 0 1984
def childLink (s : Cpu) := slice (stackRegion s) 1976 8
def saved (s : Cpu) := slice (stackRegion s) 2568 48
def linkRegion (s : Cpu) : Region := ⟨s.regs.get .rsp,8⟩
def poolRegion (base : Val) := BlsG2Add.X86_64.poolRegion (addBase base)
def arithmeticPool (base : Val) := BlsG2Add.X86_64.arithmeticPool (addBase base)
def oneRegion (base : Val) := BlsG2Add.X86_64.oneRegion (addBase base)
def imageRegion (s : Cpu) (r : FullImage) : Region := ⟨r.addr s,byteLength r.bytes⟩

def scopeAt (base : Val) (s : Cpu) : BorrowScope where
  shared p := (∃ image, (imageRegion s image).Contains p) ∨ (∃ op, (arithmeticPool base op).Contains p) ∨
    (oneRegion base).Contains p ∨ (linkRegion s).Contains p ∨
    (pointRegion (point s)).Contains p ∨ (scalarRegion s).Contains p
  exclusive p := (pointRegion (output s)).Contains p ∨ (stackRegion s).Contains p

abbrev CanRead (r : Region) (a : Authority) := ∀ p, r.Contains p → canonical p = true ∧ a.readable p
abbrev CanWrite (r : Region) (a : Authority) := ∀ p, r.Contains p → canonical p = true ∧ a.writable p

structure Resources (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  code : ∀ r : FullImage, loaded r.bytes (r.addr cpu) cpu
  codeExtent : ∀ r, (imageRegion cpu r).Valid
  executeCode : ∀ r : FullImage, ∀ i < byteLength r.bytes,
    canonical (r.addr cpu + BitVec.ofNat 64 i) = true ∧ authority.executable (r.addr cpu + BitVec.ofNat 64 i)
  sourceValid : (pointRegion (point cpu)).Valid
  outputValid : (pointRegion (output cpu)).Valid
  stackValid : (stackRegion cpu).Valid
  poolValid : (poolRegion base).Valid
  linkValid : (linkRegion cpu).Valid
  arithmeticValid : ∀ op, (arithmeticPool base op).Valid
  stackArithmetic : ∀ op, (stackRegion cpu).Disjoint (arithmeticPool base op)
  outArithmetic : ∀ op, (pointRegion (output cpu)).Disjoint (arithmeticPool base op)
  readArithmetic : ∀ op, CanRead (arithmeticPool base op) authority
  arithmeticModulus : ∀ op, readWords (byteView cpu.mem) (arithmeticPool base op).base = modulusWords
  stackSource : (stackRegion cpu).Disjoint (pointRegion (point cpu))
  stackOutput : (stackRegion cpu).Disjoint (pointRegion (output cpu))
  stackLink : (stackRegion cpu).Disjoint (linkRegion cpu)
  stackPool : (stackRegion cpu).Disjoint (poolRegion base)
  stackCode : ∀ r, (stackRegion cpu).Disjoint (imageRegion cpu r)
  outLink : (pointRegion (output cpu)).Disjoint (linkRegion cpu)
  outPool : (pointRegion (output cpu)).Disjoint (poolRegion base)
  outCode : ∀ r, (pointRegion (output cpu)).Disjoint (imageRegion cpu r)
  disjoint : (pointRegion (output cpu)).Disjoint (pointRegion (point cpu))
  readSource : CanRead (pointRegion (point cpu)) authority
  readStack : CanRead (stackRegion cpu) authority
  readPool : CanRead (poolRegion base) authority
  readLink : CanRead (linkRegion cpu) authority
  writeStack : CanWrite (stackRegion cpu) authority
  writeOutput : CanWrite (pointRegion (output cpu)) authority
  alignedSource : (point cpu).toNat % 8 = 0
  alignedOutput : (output cpu).toNat % 8 = 0
  alignedStack : (cpu.regs.get .rsp).toNat % 16 = 8
  returnCanonical : canonical (cpu.mem.readSize .q (linkRegion cpu).base) = true
  scalarValid : (scalarRegion cpu).Valid
  stackScalar : (stackRegion cpu).Disjoint (scalarRegion cpu)
  outScalar : (pointRegion (output cpu)).Disjoint (scalarRegion cpu)
  readScalar : CanRead (scalarRegion cpu) authority
  readOutput : CanRead (pointRegion (output cpu)) authority
  alignedScalar : (scalarPtr cpu).toNat % 8 = 0
  canonicalInput : Canonical (byteView cpu.mem) (point cpu)
  doubleCanonical : canonical (doubleBase base) = true
  addCanonical : canonical (addBase base) = true
  afterDouble : canonical (base+344#64) = true
  afterAdd : canonical (base+745#64) = true
  afterFinal : canonical (base+1085#64) = true
  addCallee : ∀ stage ∈ BlsG2Add.projections ++ BlsG2Add.generic,
    canonical (BlsG2Add.X86_64.calleeAddress (addBase base) stage) = true
  addDoubleReturn : canonical (addBase base+1260#64) = true
  addResume : ∀ offset ∈ BlsG2Add.x86Calls, canonical (BlsG2Add.X86_64.resume (addBase base) offset) = true
  doubleCallee : ∀ stage ∈ BlsG2Double.stages,
    canonical (BlsG2Double.X86_64.calleeAddress (doubleBase base) stage) = true
  doubleResume : ∀ offset ∈ BlsG2Double.X86_64.selectedCalls,
    canonical (BlsG2Double.X86_64.resume (doubleBase base) offset) = true
  modulusMatches : readWords (byteView cpu.mem) (poolRegion base).base = modulusWords
  inverseMatches : cpu.mem.readSize .q ((poolRegion base).base+48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  oneValid : (oneRegion base).Valid
  readOne : CanRead (oneRegion base) authority
  stackOne : (stackRegion cpu).Disjoint (oneRegion base)
  outOne : (pointRegion (output cpu)).Disjoint (oneRegion base)
  oneMatches : (readWords (byteView cpu.mem) (oneRegion base).base).value = 2^384%modulus
structure Invocation (base : Val) extends Resources base where
  codeRights : ∀ r : FullImage, CodeAuthority r.bytes (r.addr cpu) authority
  wx : ∀ p, authority.executable p → ¬authority.writable p
  scopeAuthority : ScopedAuthority (scopeAt base cpu) authority

end Crypto.BlsG2Mul.Standard.X86_64
