import Proofs.BlsSimpleSwu.RISCVDispatch
import Proofs.BlsSimpleSwu.Layout
import Proofs.BlsSimpleSwu.Plan
import Proofs.BlsFp2Inverse.RISCVInvocation
import Proofs.BlsSwuG.RISCVInvocation
import Proofs.BlsFp2SquareStandard.RISCVInvocation
import Proofs.BlsFp2MulStandard.RISCVInvocation
import Proofs.BlsFp2AddStandard.RISCVReplay
import Proofs.BlsFp2Sqrt.RISCVInvocation
import Proofs.BlsFp2Sgn0.RISCVResources
import Proofs.BlsFp2NegStandard.RISCVInvocation
import Proofs.BlsFpAdd.RISCVStandardEntryPath

set_option autoImplicit false
namespace Crypto.BlsSimpleSwu.RISCV64

open Crypto.RISCV64 (CPU Addr Memory)
open Crypto.Baseline (Region BorrowScope)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.BlsFpNeg.ARM64 (readWords)

def squareAt (base : Addr) := base + BitVec.ofInt 64 riscvSquareDelta
def mulAt (base : Addr) := base + BitVec.ofInt 64 riscvMulDelta
def addAt (base : Addr) := base + BitVec.ofInt 64 riscvAddDelta
def inverseAt (base : Addr) := base + BitVec.ofInt 64 riscvInverseDelta
def negAt (base : Addr) := base + BitVec.ofInt 64 riscvNegDelta
def scalarAt (base : Addr) := base + BitVec.ofInt 64 riscvScalarDelta
def curveAt (base : Addr) := base + BitVec.ofInt 64 riscvCurveDelta
def sqrtAt (base : Addr) := base + BitVec.ofInt 64 riscvSqrtDelta
def signAt (base : Addr) := base + BitVec.ofInt 64 riscvSignDelta

def CallSite.destination (base : Addr) : CallSite → Addr
  | .squareU => squareAt base
  | .scale => mulAt base
  | .squareZ => squareAt base
  | .denom => addAt base
  | .timesA => mulAt base
  | .invZA => inverseAt base
  | .exceptionX => mulAt base
  | .negB => negAt base
  | .invA => inverseAt base
  | .ratio => mulAt base
  | .invDen => inverseAt base
  | .plusOne => scalarAt base
  | .normalX => mulAt base
  | .curveOne => curveAt base
  | .rootOne => sqrtAt base
  | .secondX => mulAt base
  | .curveTwo => curveAt base
  | .rootTwo => sqrtAt base
  | .signU => signAt base
  | .signY => signAt base
  | .negY => negAt base

theorem call_destination (base : Addr) (site : CallSite) :
    base + BitVec.ofNat 64 site.offset + BitVec.ofInt 64 (site.delta - site.offset) =
      site.destination base := by
  rw [BitVec.add_assoc]
  cases site <;> rfl


def anchor (s : CPU) (pc : Addr) : CPU := {s with pc := pc}

inductive Image where
  | wrapper
  | inverse (i : BlsFp2Inverse.RISCV64.Image)
  | scalar
  | curve (i : BlsSwuG.RISCV64.Image)
  | square (i : BlsFp2SquareStandard.RISCV64.Image)
  | multiply (i : BlsFp2MulStandard.RISCV64.Image)
  | add (i : BlsFp2AddStandard.RISCV64.ImageId)
  | sqrt (i : BlsFp2Sqrt.RISCV64.Image)
  | sign (i : BlsFp2Sgn0.RISCV64.Image)
  | negate (i : BlsFp2NegStandard.RISCV64.Image)

def Image.bytes : Image → List (Array UInt8)
  | .wrapper => riscvInstructions
  | .inverse i => BlsFp2Inverse.RISCV64.codeBytes i
  | .scalar => BlsFpAdd.StandardImage.riscvInstructions
  | .curve i => i.bytes
  | .square i => i.bytes
  | .multiply i => i.bytes
  | .add i => i.bytes
  | .sqrt i => BlsFp2Sqrt.RISCV64.codeBytes i
  | .sign i => i.bytes
  | .negate i => i.bytes

def Image.address (s : CPU) : Image → Addr
  | .wrapper => s.pc
  | .inverse i => BlsFp2Inverse.RISCV64.codeBase (inverseAt s.pc) i
  | .scalar => scalarAt s.pc
  | .curve i => i.address (anchor s (curveAt s.pc))
  | .square i => i.addr (anchor s (squareAt s.pc))
  | .multiply i => i.addr (anchor s (mulAt s.pc))
  | .add i => i.addr (anchor s (addAt s.pc))
  | .sqrt i => BlsFp2Sqrt.RISCV64.codeBase (sqrtAt s.pc) i
  | .sign i => i.address (signAt s.pc)
  | .negate i => i.addr (anchor s (negAt s.pc))

def codeArea (s : CPU) (i : Image) : Region := ⟨i.address s, byteLength i.bytes + 2⟩

inductive Literal where
  | one | table | scalarModulus
  | invExponent | invOne | invModulus | invAdd | invNeg
  | curve (op : BlsFp2MulStandard.Operation)
  | square (op : BlsFp2SquareStandard.Operation)
  | multiply (op : BlsFp2MulStandard.Operation)
  | addModulus | rootExponent | rootHalf | rootInverseExponent | rootOne | rootModulus | rootDirect
  | signModulus | negModulus

def literalArea (s : CPU) : Literal → Region
  | .one => ⟨s.pc + BitVec.ofNat 64 riscvOneDelta, 48⟩
  | .table => ⟨s.pc + BitVec.ofNat 64 riscvTableDelta, 288⟩
  | .scalarModulus => BlsFpAdd.RISCV64.Standard.modulusRegion (scalarAt s.pc)
  | .invExponent => BlsFp2Inverse.RISCV64.exponentArea (inverseAt s.pc)
  | .invOne => BlsFp2Inverse.RISCV64.oneArea (inverseAt s.pc)
  | .invModulus => BlsFp2Inverse.RISCV64.poolArea (inverseAt s.pc)
  | .invAdd => BlsFp2Inverse.RISCV64.addArea (inverseAt s.pc)
  | .invNeg => BlsFp2Inverse.RISCV64.negArea (inverseAt s.pc)
  | .curve op => BlsSwuG.RISCV64.arithmeticPool (anchor s (curveAt s.pc)) op
  | .square op => BlsFp2SquareStandard.RISCV64.constants (anchor s (squareAt s.pc)) op
  | .multiply op => BlsFp2MulStandard.RISCV64.constants (anchor s (mulAt s.pc)) op
  | .addModulus => BlsFp2AddStandard.RISCV64.constants (anchor s (addAt s.pc))
  | .rootExponent => BlsFp2Sqrt.RISCV64.exponentArea (sqrtAt s.pc)
  | .rootHalf => BlsFp2Sqrt.RISCV64.halfArea (sqrtAt s.pc)
  | .rootInverseExponent => BlsFp2Sqrt.RISCV64.inverseExponent (sqrtAt s.pc)
  | .rootOne => BlsFp2Sqrt.RISCV64.oneArea (sqrtAt s.pc)
  | .rootModulus => BlsFp2Sqrt.RISCV64.poolArea (sqrtAt s.pc)
  | .rootDirect => BlsFp2Sqrt.RISCV64.directPool (sqrtAt s.pc)
  | .signModulus => BlsFp2Sgn0.RISCV64.constantPool (signAt s.pc)
  | .negModulus => BlsFp2NegStandard.RISCV64.constants (anchor s (negAt s.pc))

def input (s : CPU) : Region := ⟨s.reg 11, 96⟩
def output (s : CPU) : Region := ⟨s.reg 10, 192⟩

/-- 992 bytes for the wrapper, plus the 1552-byte reservation of SWU-G. -/
def frame (s : CPU) : Region := stackRegion (s.reg 2) 2544
def workingStack (s : CPU) := s.reg 2 - 992#64

def layout (s : CPU) : Layout :=
  ⟨(input s).base, (literalArea s .table).base, workingStack s, regionSlice (frame s) 0 1552⟩

def readPair (m : Memory) (p : Addr) : Value := (BlsFp6Neg.readFp2 m p).values
def parameter (s : CPU) := readPair s.mem (input s).base

def scope (s : CPU) : BorrowScope where
  shared p := (input s).Contains p ∨ (∃ i, (codeArea s i).Contains p) ∨
    (∃ k, (literalArea s k).Contains p)
  exclusive p := (output s).Contains p ∨ (frame s).Contains p

#print axioms call_destination

end Crypto.BlsSimpleSwu.RISCV64
