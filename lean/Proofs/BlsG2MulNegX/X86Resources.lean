import Proofs.BlsG2MulNegX.X86Family
import Proofs.BlsG2MulNegX.X86Calls
import Proofs.BlsG2MulNegX.Memory
import Proofs.BlsG2Mul.X86StandardEqual
import Proofs.BlsG2Mul.Memory
import Proofs.BlsG2Add.Representation
import Proofs.BlsG2Double.X86Resources

set_option autoImplicit false
set_option maxRecDepth 13000

namespace Crypto.BlsG2MulNegX.X86_64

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

open Crypto.BlsG2Mul (Canonical Holds)
open Crypto.BlsG2MulNegXImage
open Crypto.BlsG2Mul.Standard.X86_64 (CanRead CanWrite)
open Crypto.BlsFp6Mul.X86_64 (Subset)
open EthLib.Cryptography.Bls (blsX)

def point (s : Cpu) := s.regs.get .rdi
def pos (s : Cpu) := s.regs.get .rsi
def neg (s : Cpu) := s.regs.get .rdx
def inputPoint (s : Cpu) := BlsG2Double.decode (BlsG2Double.readPoint (byteView s.mem) (point s))
def stackRegion (s : Cpu) : Region := ⟨s.regs.get .rsp-3160#64,3160⟩
def childLink (s : Cpu) := slice (stackRegion s) 3096 8
def parameter (base : Val) := base+BitVec.ofInt 64 x86ParameterDelta
def poolRegion (base : Val) := BlsG2Mul.Standard.X86_64.poolRegion (mulBase base)
def arithmeticPool (base : Val) := BlsG2Mul.Standard.X86_64.arithmeticPool (mulBase base)
def oneRegion (base : Val) := BlsG2Mul.Standard.X86_64.oneRegion (mulBase base)
def negPool (base : Val) := BlsG2Neg.X86_64.fpModulus (negBase base)
def imageRegion (s : Cpu) (r : FullImage) : Region := ⟨r.addr s,byteLength r.bytes⟩

inductive Input where
  | point | scalar | link | one | negModulus
  | arithmetic (op : BlsFp2MulStandard.Operation)

inductive Output where
  | stack | pos | neg
  deriving DecidableEq

def source (base : Val) (s : Cpu) : Input → Region
  | .point => pointRegion (point s)
  | .scalar => ⟨parameter base,32⟩
  | .link => entryLink s
  | .one => oneRegion base
  | .negModulus => negPool base
  | .arithmetic op => arithmeticPool base op

def destination (s : Cpu) : Output → Region
  | .stack => stackRegion s
  | .pos => pointRegion (pos s)
  | .neg => pointRegion (neg s)

def scopeAt (base : Val) (s : Cpu) : BorrowScope where
  shared p := (∃ image, (imageRegion s image).Contains p) ∨ ∃ i, (source base s i).Contains p
  exclusive p := ∃ i, (destination s i).Contains p

structure Resources (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  code : ∀ r : FullImage, loaded r.bytes (r.addr cpu) cpu
  codeExtent : ∀ r, (imageRegion cpu r).Valid
  executeCode : ∀ r : FullImage, ∀ i < byteLength r.bytes,
    canonical (r.addr cpu + BitVec.ofNat 64 i) = true ∧ authority.executable (r.addr cpu + BitVec.ofNat 64 i)
  sourceValid : ∀ i, (source base cpu i).Valid
  destValid : ∀ i, (destination cpu i).Valid
  immutable : ∀ j i, (destination cpu j).Disjoint (source base cpu i)
  disjoint : ∀ i j, i ≠ j → (destination cpu i).Disjoint (destination cpu j)
  separate : ∀ j r, (destination cpu j).Disjoint (imageRegion cpu r)
  reads : ∀ i, CanRead (source base cpu i) authority
  readDest : ∀ i, CanRead (destination cpu i) authority
  writes : ∀ i, CanWrite (destination cpu i) authority
  alignedSource : (point cpu).toNat % 8 = 0
  alignedPos : (pos cpu).toNat % 8 = 0
  alignedNeg : (neg cpu).toNat % 8 = 0
  alignedParameter : (parameter base).toNat % 8 = 0
  alignedStack : (cpu.regs.get .rsp).toNat % 16 = 8
  returnCanonical : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  canonicalInput : Canonical (byteView cpu.mem) (point cpu)
  parameterMatches : (Crypto.P256.ModAdd.ARM64.readLimbs (byteView cpu.mem) (parameter base)).value = blsX
  negModulus : Crypto.BlsFpNeg.X86_64.memoryWords cpu (negPool base).base = modulusWords
  mulTarget : canonical (mulBase base) = true
  negTarget : canonical (negBase base) = true
  mulReturn : canonical (base+35#64) = true
  negReturn : canonical (base+46#64) = true
  doubleCanonical : canonical (BlsG2Mul.Standard.X86_64.doubleBase (mulBase base)) = true
  addCanonical : canonical (BlsG2Mul.Standard.X86_64.addBase (mulBase base)) = true
  afterDouble : canonical (mulBase base+344#64) = true
  afterAdd : canonical (mulBase base+745#64) = true
  afterFinal : canonical (mulBase base+1085#64) = true
  addCallee : ∀ stage ∈ BlsG2Add.projections ++ BlsG2Add.generic,
    canonical (BlsG2Add.X86_64.calleeAddress (BlsG2Mul.Standard.X86_64.addBase (mulBase base)) stage) = true
  addDoubleReturn : canonical (BlsG2Mul.Standard.X86_64.addBase (mulBase base)+1260#64) = true
  addResume : ∀ offset ∈ BlsG2Add.x86Calls, canonical (BlsG2Add.X86_64.resume (BlsG2Mul.Standard.X86_64.addBase (mulBase base)) offset) = true
  doubleCallee : ∀ stage ∈ BlsG2Double.stages,
    canonical (BlsG2Double.X86_64.calleeAddress (BlsG2Mul.Standard.X86_64.doubleBase (mulBase base)) stage) = true
  doubleResume : ∀ offset ∈ BlsG2Double.X86_64.selectedCalls,
    canonical (BlsG2Double.X86_64.resume (BlsG2Mul.Standard.X86_64.doubleBase (mulBase base)) offset) = true
  arithmeticModulus : ∀ op, readWords (byteView cpu.mem) (arithmeticPool base op).base = modulusWords
  modulusMatches : readWords (byteView cpu.mem) (poolRegion base).base = modulusWords
  inverseMatches : cpu.mem.readSize .q ((poolRegion base).base+48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  oneMatches : (readWords (byteView cpu.mem) (oneRegion base).base).value = 2^384%modulus
structure Invocation (base : Val) extends Resources base where
  codeRights : ∀ r : FullImage, CodeAuthority r.bytes (r.addr cpu) authority
  wx : ∀ p, authority.executable p → ¬authority.writable p
  scopeAuthority : ScopedAuthority (scopeAt base cpu) authority


def clippedAuthority (base : Val) (s : Cpu) (a : Authority) : Authority :=
  ⟨fun p => a.readable p ∧ (scopeAt base s).protected p,
   fun p => a.writable p ∧ (scopeAt base s).exclusive p,
   fun p => a.executable p ∧ ∃ image, (imageRegion s image).Contains p⟩

def clip {base : Val} (c : Resources base) : Invocation base := by
  let scope := scopeAt base c.cpu
  let auth := clippedAuthority base c.cpu c.authority
  have wx : ∀ p, auth.executable p → ¬auth.writable p := by
    intro p exec write
    obtain ⟨image, code⟩ := exec.2
    obtain ⟨j,hit⟩ := write.2
    exact c.separate j image p ⟨hit,code⟩
  exact {
    toResources := { c with
      authority := auth
      executeCode := fun image i fit =>
        ⟨(c.executeCode image i fit).1, (c.executeCode image i fit).2,
          image, caller_region_contains_offset _ (c.codeExtent image) i fit⟩
      reads := fun i p h => ⟨(c.reads i p h).1,(c.reads i p h).2,.inl (.inr ⟨i,h⟩)⟩
      readDest := fun i p h => ⟨(c.readDest i p h).1,(c.readDest i p h).2,.inr ⟨i,h⟩⟩
      writes := fun i p h => ⟨(c.writes i p h).1,(c.writes i p h).2,i,h⟩ }
    codeRights := fun image => ⟨fun i fit =>
      ⟨(c.executeCode image i fit).1, (c.executeCode image i fit).2,
        image, caller_region_contains_offset _ (c.codeExtent image) i fit⟩, wx⟩
    wx := wx
    scopeAuthority := ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => .inl (.inl h.2)⟩ }

theorem clip_subset {base : Val} (c : Resources base) : Subset (clip c).authority c.authority :=
  ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.1⟩

end Crypto.BlsG2MulNegX.X86_64
