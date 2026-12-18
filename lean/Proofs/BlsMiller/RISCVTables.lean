import Proofs.BlsMiller.RISCVEmbed
import Proofs.BlsMiller.RISCVSchedule
import Proofs.BlsMiller.Grants
import Proofs.BlsG2Add.RISCVResources

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4100000

namespace Crypto.BlsMiller.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Baseline (Region)

def arithmeticPool (k : Bool) (s : CPU) (op : BlsFp2MulStandard.Operation) : Region :=
  BlsFp2MulStandard.RISCV64.constants (anchor k s .mul) op

def negPool (k : Bool) (s : CPU) : Region :=
  BlsFp2NegStandard.RISCV64.constants (anchor k s .neg)

def oneRegion (s : CPU) : Region :=
  ⟨s.pc + BitVec.ofInt 64 BlsMillerAdd.Image.riscvOneDelta,48⟩

def squareOperation : BlsFp2SquareStandard.Operation → BlsFp2MulStandard.Operation
  | .add => .add
  | .subtract => .subtract
  | .multiply => .multiply

variable {k : Bool} {s child : CPU}

theorem mul_table (pc : child.pc = (anchor k s .mul).pc) (op : BlsFp2MulStandard.Operation) :
    BlsFp2MulStandard.RISCV64.constants child op = arithmeticPool k s op := by
  cases op <;> simp only [arithmeticPool,BlsFp2MulStandard.RISCV64.constants,pc]

theorem neg_table (pc : child.pc = (anchor k s .neg).pc) :
    BlsFp2NegStandard.RISCV64.constants child = negPool k s := by
  simp only [negPool,BlsFp2NegStandard.RISCV64.constants,BlsFp2NegStandard.RISCV64.calleeAddr,pc]

theorem square_table (pc : child.pc = (anchor k s .square).pc) (op : BlsFp2SquareStandard.Operation) :
    BlsFp2SquareStandard.RISCV64.constants child op = arithmeticPool k s (squareOperation op) := by
  cases k <;> cases op <;> simp only [BlsFp2SquareStandard.RISCV64.constants,pc,arithmeticPool,
    squareOperation,BlsFp2MulStandard.RISCV64.constants,anchor,BitVec.add_assoc] <;> rfl

theorem add_table (pc : child.pc = (anchor k s .add).pc) (dbl : k = false) :
    BlsFp2AddStandard.RISCV64.constants child = arithmeticPool k s .add := by
  subst k
  simp only [BlsFp2AddStandard.RISCV64.constants,BlsFp2AddStandard.RISCV64.childBase,pc,
    BlsFpAdd.RISCV64.Standard.modulusRegion,BlsFpAdd.RISCV64.Standard.entryConstantAddr,
    arithmeticPool,BlsFp2MulStandard.RISCV64.constants,anchor,BitVec.add_assoc]
  rfl

theorem sub_table (pc : child.pc = (anchor k s .sub).pc) :
    BlsFp2SubStandard.RISCV64.constants child = arithmeticPool k s .subtract := by
  cases k <;> simp only [BlsFp2SubStandard.RISCV64.constants,BlsFp2SubStandard.RISCV64.childBase,pc,
    BlsFpSub.RISCV64.Standard.modulusRegion,BlsFpSub.RISCV64.Standard.poolAddr,
    arithmeticPool,BlsFp2MulStandard.RISCV64.constants,anchor,BitVec.add_assoc] <;> rfl

theorem scaleX_table (pc : child.pc = (anchor k s .scaleX).pc) :
    BlsFp2MulFpStandard.RISCV64.constants child = arithmeticPool k s .multiply := by
  cases k <;> simp only [BlsFp2MulFpStandard.RISCV64.constants,BlsFp2MulFpStandard.RISCV64.childBase,pc,
    arithmeticPool,BlsFp2MulStandard.RISCV64.constants,anchor,BitVec.add_assoc] <;> rfl


theorem sum_table (pc : child.pc = (sumAnchor s).pc) (op : BlsFp2MulStandard.Operation) :
    BlsG2Add.RISCV64.arithmeticPool child op = arithmeticPool true s op := by
  cases op <;> simp only [BlsG2Add.RISCV64.arithmeticPool,BlsG2Double.RISCV64.arithmeticPool,
    BlsFp2MulStandard.RISCV64.constants,BlsG2Double.RISCV64.anchor,BlsG2Add.RISCV64.doubleAnchor,
    pc,sumAnchor,arithmeticPool,anchor,BitVec.add_assoc] <;> rfl

theorem sum_one (pc : child.pc = (sumAnchor s).pc) :
    BlsG2Add.RISCV64.oneRegion child = oneRegion s := by
  simp only [BlsG2Add.RISCV64.oneRegion,pc,sumAnchor,oneRegion,BitVec.add_assoc]
  rfl

#print axioms mul_table
#print axioms neg_table
#print axioms square_table
#print axioms add_table
#print axioms sub_table
#print axioms scaleX_table
#print axioms sum_table
#print axioms sum_one

end Crypto.BlsMiller.RISCV64
