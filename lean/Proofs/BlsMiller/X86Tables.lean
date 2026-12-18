import Proofs.BlsMiller.X86Linked
import Proofs.BlsG2Add.X86Resources
import Proofs.BlsFp2MulStandard.X86Invocation
import Proofs.BlsFp2SquareStandard.X86Invocation
import Proofs.BlsFp2AddStandard.X86Resources
import Proofs.BlsFp2SubStandard.X86Resources
import Proofs.BlsFp2MulFpStandard.X86Resources

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 5200000

namespace Crypto.BlsMiller.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)

variable [FeatureProfile]

def arithmeticPool (k : Bool) (s : Cpu) :=
  BlsFp2MulStandard.X86_64.poolRegion hasADX (anchor k s .mul)

def negPool (k : Bool) (s : Cpu) :=
  BlsFp2NegStandard.X86_64.modulusTable (anchor k s .neg)

def oneRegion (s : Cpu) : Region :=
  ⟨s.rip + BitVec.ofInt 64 (if hasADX then BlsMillerAdd.Image.x86ADXOneDelta
    else BlsMillerAdd.Image.x86OneDelta),48⟩

def squareOperation : BlsFp2SquareStandard.Operation → BlsFp2MulStandard.Operation
  | .add => .add
  | .subtract => .subtract
  | .multiply => .multiply

variable {k : Bool} {s child : Cpu}

theorem mul_table (pc : child.rip = (anchor k s .mul).rip) (op : BlsFp2MulStandard.Operation) :
    BlsFp2MulStandard.X86_64.poolRegion hasADX child op = arithmeticPool k s op := by
  cases op <;> simp only [arithmeticPool,BlsFp2MulStandard.X86_64.poolRegion,pc]

theorem neg_table (pc : child.rip = (anchor k s .neg).rip) :
    BlsFp2NegStandard.X86_64.modulusTable child = negPool k s := by
  simp only [negPool,BlsFp2NegStandard.X86_64.modulusTable,pc]

theorem add_table (pc : child.rip = (anchor false s .add).rip) :
    BlsFp2AddStandard.X86_64.pool hasADX child.rip = arithmeticPool false s .add := by
  cases ‹FeatureProfile› with
  | mk fast => cases fast <;> simp only [BlsFp2AddStandard.X86_64.pool,BlsFp2AddStandard.X86_64.childBase,pc,
    BlsFpAdd.X86_64.Standard.constantRegion,arithmeticPool,BlsFp2MulStandard.X86_64.poolRegion,
    BlsFp2MulStandard.X86_64.imageAddress,BlsFp2MulStandard.X86_64.callee,anchor,BitVec.add_assoc] <;>
    (try simp only [hasADX]) <;> rfl

theorem sub_table (pc : child.rip = (anchor k s .sub).rip) :
    BlsFp2SubStandard.X86_64.pool hasADX child.rip = arithmeticPool k s .subtract := by
  cases ‹FeatureProfile› with
  | mk fast => cases fast <;> cases k <;> simp only [BlsFp2SubStandard.X86_64.pool,BlsFp2SubStandard.X86_64.childBase,pc,
    BlsFpSub.X86_64.Standard.constantRegion,arithmeticPool,BlsFp2MulStandard.X86_64.poolRegion,
    BlsFp2MulStandard.X86_64.imageAddress,BlsFp2MulStandard.X86_64.callee,anchor,BitVec.add_assoc] <;>
    (try simp only [hasADX]) <;> rfl

theorem scaleX_table (pc : child.rip = (anchor k s .scaleX).rip) :
    BlsFp2MulFpStandard.X86_64.pool hasADX child.rip = arithmeticPool k s .multiply := by
  cases ‹FeatureProfile› with
  | mk fast => cases fast <;> cases k <;> simp only [BlsFp2MulFpStandard.X86_64.pool,BlsFp2MulFpStandard.X86_64.childBase,pc,
    BlsFpMul.X86_64.StandardCall.poolRegion,
    BlsFpMul.X86_64.ADX.poolRegion,arithmeticPool,BlsFp2MulStandard.X86_64.poolRegion,
    BlsFp2MulStandard.X86_64.imageAddress,BlsFp2MulStandard.X86_64.callee,anchor,BitVec.add_assoc] <;>
    (try simp only [hasADX, if_true]) <;> rfl

theorem square_table (pc : child.rip = (anchor k s .square).rip) (op : BlsFp2SquareStandard.Operation) :
    BlsFp2SquareStandard.X86_64.poolRegion hasADX child op = arithmeticPool k s (squareOperation op) := by
  cases ‹FeatureProfile› with
  | mk fast => cases fast <;> cases k <;> cases op <;> simp only [squareOperation,BlsFp2SquareStandard.X86_64.poolRegion,BlsFp2SquareStandard.X86_64.imageAddress,
    BlsFp2SquareStandard.X86_64.x86Callee,pc,BlsFpMul.X86_64.StandardCall.poolRegion,
    BlsFpMul.X86_64.ADX.poolRegion,arithmeticPool,BlsFp2MulStandard.X86_64.poolRegion,
    BlsFp2MulStandard.X86_64.imageAddress,BlsFp2MulStandard.X86_64.callee,anchor,BitVec.add_assoc] <;>
    (try simp only [hasADX, if_true]) <;> rfl

theorem sum_table (pc : child.rip = (sumAnchor s).rip) (op : BlsFp2MulStandard.Operation) :
    BlsG2Add.X86_64.arithmeticPool child.rip op = arithmeticPool true s op := by
  cases ‹FeatureProfile› with
  | mk fast => cases fast <;> cases op <;> simp only [BlsG2Add.X86_64.arithmeticPool,BlsG2Double.X86_64.arithmeticPool,pc,sumAnchor,
    BlsFpMul.X86_64.StandardCall.poolRegion,
    BlsFpMul.X86_64.ADX.poolRegion,arithmeticPool,BlsFp2MulStandard.X86_64.poolRegion,
    BlsFp2MulStandard.X86_64.imageAddress,BlsFp2MulStandard.X86_64.callee,anchor,BitVec.add_assoc] <;>
    (try simp only [hasADX, if_true]) <;> rfl


theorem sum_one (pc : child.rip = (sumAnchor s).rip) :
    BlsG2Add.X86_64.oneRegion child.rip = oneRegion s := by
  simp only [BlsG2Add.X86_64.oneRegion,pc,sumAnchor,oneRegion,BitVec.add_assoc,sumDelta]
  cases h : hasADX <;> rfl

#print axioms mul_table
#print axioms neg_table
#print axioms add_table
#print axioms sub_table
#print axioms scaleX_table
#print axioms square_table
#print axioms sum_table
#print axioms sum_one

end Crypto.BlsMiller.X86_64
