import Proofs.BlsG1InSubgroup.RISCVArithmeticBlock

namespace Crypto.BlsG1InSubgroup.RISCV64

open EthLib.Cryptography.Bls (Fp)
open scoped EthLib.Cryptography.Bls.Fp

set_option maxRecDepth 20000

def coordinates (x y z : Fp) (j : Fin 3) : Fp := [x,y,z][j.val]'j.isLt

def pointScratch (x y z : Fp) (j : Fin 7) : Option Fp :=
  [some x,some y,some z,none,none,none,none][j.val]'j.isLt

def workX (p q : Fin 3 → Fp) (beta : Fp) : ScratchValues :=
  let values := pointScratch (q 0) (q 1) (q 2)
  let values := arithWrite 0 values (q 2) (q 2)
  let values := arithWrite 1 values (p 2) (p 2)
  let values := arithWrite 2 values (p 0) beta
  let values := arithWrite 3 values (p 0 * beta) (q 2 * q 2)
  arithWrite 4 values (q 0) (p 2 * p 2)

def workY (p q : Fin 3 → Fp) (beta : Fp) : ScratchValues :=
  let values := workX p q beta
  let zq := q 2 * q 2 * q 2
  let zp := p 2 * p 2 * p 2
  let values := arithWrite 5 values (q 2 * q 2) (q 2)
  let values := arithWrite 6 values (p 2 * p 2) (p 2)
  let values := arithWrite 7 values (p 1) zq
  let values := arithWrite 8 values (q 1) zp
  arithWrite 9 values (p 1 * zq) (q 1 * zp)

theorem x_block (p q : Fin 3 → Fp) (beta : Fp) :
    ArithmeticBlock p beta [0,1,2,3,4] 120#64 (pointScratch (q 0) (q 1) (q 2)) 180#64 (workX p q beta) := by
  exact .cons 0 (q 2) (q 2) rfl rfl <|
    .cons 1 (p 2) (p 2) rfl rfl <|
    .cons 2 (p 0) beta rfl rfl <|
    .cons 3 (p 0 * beta) (q 2 * q 2) rfl rfl <|
    .cons 4 (q 0) (p 2 * p 2) rfl rfl <| .nil _ _

theorem y_block (p q : Fin 3 → Fp) (beta : Fp) :
    ArithmeticBlock p beta [5,6,7,8,9] 226#64 (workX p q beta) 280#64 (workY p q beta) := by
  let zq := q 2 * q 2 * q 2
  let zp := p 2 * p 2 * p 2
  exact .cons 5 (q 2 * q 2) (q 2) rfl rfl <|
    .cons 6 (p 2 * p 2) (p 2) rfl rfl <|
    .cons 7 (p 1) zq rfl rfl <|
    .cons 8 (q 1) zp rfl rfl <|
    .cons 9 (p 1 * zq) (q 1 * zp) rfl rfl <| .nil _ _

theorem x_operands (p q : Fin 3 → Fp) (beta : Fp) :
    workX p q beta 6 = some ((p 0 * beta) * (q 2 * q 2)) ∧
    workX p q beta 5 = some (q 0 * (p 2 * p 2)) := ⟨rfl,rfl⟩

theorem y_operand (p q : Fin 3 → Fp) (beta : Fp) :
    workY p q beta 3 = some (p 1 * (q 2 * q 2 * q 2) + q 1 * (p 2 * p 2 * p 2)) := rfl

#print axioms x_block
#print axioms y_block

end Crypto.BlsG1InSubgroup.RISCV64
