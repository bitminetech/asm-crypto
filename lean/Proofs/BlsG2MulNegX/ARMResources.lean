import Proofs.BlsG2MulNegX.ARMLinked
import Proofs.BlsG2Mul.ARMResources
import Proofs.BlsG2Neg.ARM64Call

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG2MulNegX.ARM64
open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Kzg.FrMul (pack)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.BlsG2Add.ARM64 (constantPool squaredPool squarePool)
open Crypto.BlsG2Mul.ARM64 (oneRegion addBase)
open Crypto.BlsG2Neg.ARM64 (fpModulus wrapperRegion fpCode)
open Crypto.BlsG2MulNegXImage

def point (s : State) := s.readReg64 .x0
def pos (s : State) := s.readReg64 .x1
def neg (s : State) := s.readReg64 .x2
def parameter (base : Word) := base + BitVec.ofInt 64 arm64ParameterDelta
def stackRegion (s : State) : Region := ⟨s.sp-2816#64,2816⟩
def frame (s : State) : Region := ⟨s.sp-96#64,96⟩
def imageAt (base : Word) (i : Image) := i.program base

def imageRegion (base : Word) : Image → Region
  | .wrapper => ⟨base,88⟩
  | .mul r => BlsG2Mul.ARM64.imageRegion (mulBase base) r
  | .neg .wrapper => wrapperRegion (negBase base)
  | .neg .callee => fpCode (negBase base)

inductive Input where
  | point | scalar | modulus | squared | one | negModulus
  | square (operation : BlsG2Double.ARM64.SquareOperation)

inductive Output where
  | stack | pos | neg
  deriving DecidableEq

def sourceAt (base src : Word) : Input → Region
  | .point => pointRegion src
  | .scalar => ⟨parameter base,32⟩
  | .modulus => constantPool (addBase (mulBase base))
  | .squared => squaredPool (addBase (mulBase base))
  | .one => oneRegion (mulBase base)
  | .square op => squarePool (addBase (mulBase base)) op
  | .negModulus => fpModulus (negBase base)

def source (base : Word) (s : State) := sourceAt base (point s)

def destAt (stk : Region) (u v : Word) : Output → Region
  | .stack => stk
  | .pos => pointRegion u
  | .neg => pointRegion v

def destination (s : State) := destAt (stackRegion s) (pos s) (neg s)

def scopeAt (base : Word) (s : State) : BorrowScope where
  shared p := (∃ i, (imageRegion base i).Contains p) ∨ ∃ i, (source base s i).Contains p
  exclusive p := ∃ i, (destination s i).Contains p

structure Resources (base : Word) where
  cpu : State
  pc : cpu.pc = base
  live : cpu.status = .Running
  code : ∀ i, (imageAt base i).CodeLoaded cpu.mem
  codeValid : ∀ i, (imageRegion base i).Valid
  sourceValid : ∀ i, (source base cpu i).Valid
  destValid : ∀ i, (destination cpu i).Valid
  disjoint : ∀ i j, i ≠ j → (destination cpu i).Disjoint (destination cpu j)
  immutable : ∀ i j, (destination cpu i).Disjoint (source base cpu j)
  separate : ∀ i j, (destination cpu i).Disjoint (imageRegion base j)
  reads : ∀ i p, (source base cpu i).Contains p → cpu.mem.canRead p 1 = true
  readDest : ∀ i p, (destination cpu i).Contains p → cpu.mem.canRead p 1 = true
  writes : ∀ i p, (destination cpu i).Contains p → cpu.mem.canWrite p 1 = true
  aligned : cpu.spAligned = true
  alignedReturn : (cpu.readReg64 .lr).toNat % 4 = 0
  alignedSource : (point cpu).toNat % 8 = 0
  alignedPos : (pos cpu).toNat % 8 = 0
  alignedNeg : (neg cpu).toNat % 8 = 0
  alignedBase : base.toNat % 8 = 0
  canonical : BlsG2Mul.Canonical cpu.mem (point cpu)
  parameterMatches : (Crypto.P256.ModAdd.ARM64.readLimbs cpu.mem (parameter base)).value =
    EthLib.Cryptography.Bls.blsX
  modulusMatches : readWords cpu.mem (source base cpu .modulus).base = modulusWords
  inverseMatches : cpu.mem.read64 ((source base cpu .modulus).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  squaredMatches : pack (BlsFp2Mul.ARM64.readWords cpu.mem (source base cpu .squared).base 12) = BlsFpNeg.modulus * BlsFpNeg.modulus
  squareModuli : ∀ op, readWords cpu.mem (source base cpu (.square op)).base = modulusWords
  squareInverse : cpu.mem.read64 ((source base cpu (.square .multiply)).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  oneMatches : (readWords cpu.mem (source base cpu .one).base).value = 2^384 % modulus
  negModulus : readWords cpu.mem (source base cpu .negModulus).base = modulusWords

structure Invocation (base : Word) extends Resources base where
  permissions : ScopedPermissions (scopeAt base cpu) cpu.mem

end Crypto.BlsG2MulNegX.ARM64
