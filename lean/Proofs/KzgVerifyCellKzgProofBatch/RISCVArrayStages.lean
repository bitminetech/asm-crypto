import Proofs.KzgVerifyCellKzgProofBatch.RISCVArrayFinish
import Proofs.Poly1305.RISCV64Init

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Arrays

open Blocks (Context Passed Path)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute execute_append observations)
open Blocks (lower)

def withStrides (s : CPU) := execute strides s
def withPoints (s : CPU) := execute points (withStrides s)
def withScalars (s : CPU) := execute scalars (withPoints s)
def cpu (s : CPU) := execute ops s
def events (s : CPU) := observations ops s

theorem cpu_eq (s : CPU) : cpu s = execute finish (withScalars s) := by
  simp only [cpu,ops,withScalars,withPoints,withStrides,execute_append]

structure Start (c : Context) (l : Layout) (v : Input) (s t : CPU) : Prop where
  passed : Passed c l v s t
  grants : Crypto.AES128CTR.RISCV64.DataGrants (ops.map lower) t

variable {c : Context} {l : Layout} {v : Input} {u s t : CPU}

theorem Start.sizes (_h : Start c l v u s) :
    Keep s (withStrides s) ∧ (withStrides s).mem = s.mem ∧ (withStrides s).pc = s.pc + 22#64 ∧
    (withStrides s).reg 5 = 278528#64 + s.reg 22 ∧
    (withStrides s).reg 6 = s.reg 24 <<< 3 ∧
    (withStrides s).reg 7 = s.reg 24 <<< 5 ∧
    (withStrides s).reg 28 = 144#64 * s.reg 24 := by
  exact strides_effect s

theorem Start.points (_h : Start c l v u s) :
    Keep (withStrides s) (withPoints s) ∧ (withPoints s).mem = pointMemory (withStrides s) ∧ (withPoints s).pc = (withStrides s).pc + 18#64 ∧
    (withPoints s).reg 7 = (withStrides s).reg 7 ∧
    (withPoints s).reg 5 = (withStrides s).reg 5 + (withStrides s).reg 6 + (withStrides s).reg 6 + (withStrides s).reg 28 + (withStrides s).reg 28 := by
  exact points_effect (withStrides s)

theorem Start.scalars (_h : Start c l v u s) :
    Keep (withPoints s) (withScalars s) ∧ (withScalars s).mem = scalarMemory (withPoints s) ∧ (withScalars s).pc = (withPoints s).pc + 24#64 ∧
    (withScalars s).reg 5 = (withPoints s).reg 5 + ((withPoints s).reg 24 <<< 11) + (withPoints s).reg 7 + (withPoints s).reg 7 + (withPoints s).reg 7 + (withPoints s).reg 7 := by
  exact scalars_effect (withPoints s)

theorem Start.finish (_h : Start c l v u s) :
    Keep (withScalars s) (cpu s) ∧ (cpu s).pc = (withScalars s).pc + 22#64 ∧
    (cpu s).reg 25 = 0 ∧
    (cpu s).mem = lastMemory (withScalars s) := by
  rw [cpu_eq]
  exact finish_effect (withScalars s)

attribute [local irreducible] withStrides withPoints withScalars

theorem Start.keep (h : Start c l v u s) : Keep s (cpu s) :=
  ((h.sizes.1.trans h.points.1).trans h.scalars.1).trans h.finish.1

theorem Start.loop (h : Start c l v u s) : (cpu s).pc = c.base + 212#64 := by
  rw [h.finish.2.1,h.scalars.2.2.1,h.points.2.2.1,h.sizes.2.2.1,h.passed.pc]
  simp only [BitVec.add_assoc]
  rfl

theorem Start.path (h : Start c l v u s) : Path c s (events s) (cpu s) :=
  replay h.passed h.grants

#print axioms Start.keep
#print axioms Start.loop
#print axioms Start.path
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Arrays
