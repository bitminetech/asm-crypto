import Proofs.BlsMillerLoop.RISCVSeedTrace

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open Crypto.RISCV64 (CPU Instruction)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (execute scalar scalar_step Op)

def seedDest (acc : Bool) (s : Crypto.RISCV64.CPU) : Word := if acc then s.reg 9 else s.reg 23 + 480#64
def oneSite (acc : Bool) : Nat := if acc then 130 else 66
def poolAddr (base : Word) : Word := base + BitVec.ofInt 64 riscvOneDelta
def clearCount (acc : Bool) : Nat := if acc then 66 else 6
def limbWidth (acc : Bool) : Word := if acc then 16#64 else 18#64
def clearWidth (acc : Bool) : Word := if acc then 8#64 else 6#64

def xySetup : List Op := [scalar (.add 29 0 23) 2,scalar (.addi 30 23 288) 4,scalar (.addi 7 0 24) 2]
def limbSetup (acc : Bool) : List Op := one (oneSite acc) ++
  [if acc then scalar (.add 30 0 9) 2 else scalar (.addi 30 23 480) 4,scalar (.addi 7 0 6) 2]
def clearSetup (acc : Bool) : List Op :=
  if acc then [scalar (.addi 30 9 48) 4,scalar (.addi 7 0 66) 4]
  else [scalar (.addi 30 23 528) 4,scalar (.addi 7 0 6) 2]

theorem SeedBlock.thenBlock {s t u : Crypto.RISCV64.CPU} {i j : Word} {m n : Arm64.Memory}
    (h : SeedBlock s t i m) (g : SeedBlock t u j n) : SeedBlock s u (i+j) n :=
  ⟨h.kept.trans g.kept,g.stack.trans h.stack,by rw [g.pc,h.pc,BitVec.add_assoc],
    g.mem⟩

theorem Carried.dest {s t : Crypto.RISCV64.CPU} (h : Carried s t) (acc : Bool) :
    seedDest acc t = seedDest acc s := by
  cases acc
  · exact congrArg (· + 480#64) h.s23
  · exact h.s9

theorem prepare_xy (s : Crypto.RISCV64.CPU) :
    let t := execute (xySetup) s
    SeedBlock s t 8#64 (memory s) ∧ t.reg 29 = s.reg 23 ∧ t.reg 30 = s.reg 23 + 288#64 ∧ t.reg 7 = 24#64 := by
  dsimp only
  all_goals refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩,?_,?_,?_⟩
  all_goals simp (config := {decide := true}) [xySetup,memory,
      execute,scalar_step,Instruction.step,CPU.advance,CPU.reg,CPU.put,BitVec.add_assoc]

theorem prepare_limb (s : Crypto.RISCV64.CPU) (acc : Bool) (base : Word) (pc : s.pc = base + BitVec.ofNat 64 (oneSite acc)) :
    let t := execute (limbSetup acc) s
    SeedBlock s t (limbWidth acc) (memory s) ∧ t.reg 29 = poolAddr base ∧ t.reg 30 = seedDest acc s ∧ t.reg 7 = 6#64 := by
  cases acc <;> dsimp only
  all_goals refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩,?_,?_,?_⟩
  all_goals simp (config := {decide := true}) [limbSetup,memory,seedDest,limbWidth,
      execute,scalar_step,Instruction.step,CPU.advance,CPU.reg,CPU.put,one,locate,pc,poolAddr,oneSite,BitVec.add_assoc]

theorem prepare_clear (s : Crypto.RISCV64.CPU) (acc : Bool) :
    let t := execute (clearSetup acc) s
    SeedBlock s t (clearWidth acc) (memory s) ∧ t.reg 30 = seedDest acc s + 48#64 ∧ t.reg 7 = BitVec.ofNat 64 (clearCount acc) := by
  cases acc <;> dsimp only
  all_goals refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩,?_,?_⟩
  all_goals simp (config := {decide := true}) [clearSetup,memory,seedDest,clearWidth,
      execute,scalar_step,Instruction.step,CPU.advance,CPU.reg,CPU.put,clearCount,BitVec.add_assoc]

#print axioms SeedBlock.thenBlock
#print axioms Carried.dest
#print axioms prepare_xy
#print axioms prepare_limb
#print axioms prepare_clear

end Crypto.BlsMillerLoop.RISCV64
