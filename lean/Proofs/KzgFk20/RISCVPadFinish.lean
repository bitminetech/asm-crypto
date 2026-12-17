import Proofs.KzgFk20.RISCVPadStep
import Proofs.KzgFk20.PadSpec

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.RISCV64
open Crypto.RISCV64 (CPU Access Addr)
open Crypto.X25519.Invert.RISCV64 (execute scalar Op observations DataGrants)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : CPU} {c : Pad} {i j k off : Nat}

theorem execute_join (l r : List Op) (s : CPU) : execute (l ++ r) s = execute r (execute l s) := by
  simp only [execute,List.foldl_append]

def axisX := padX ++ copyX ++ copyX ++ copyX ++ copyX ++ copyX ++ copyX

def axisY := padY ++ copyX ++ copyX ++ copyX ++ copyX ++ copyX ++ copyX

def axisZ := padZ ++ zeroZ ++ zeroZ ++ zeroZ ++ zeroZ ++ zeroZ ++ zeroZ

def pad := axisX ++ axisY ++ axisZ
theorem pad_axes : pad = axisX ++ axisY ++ axisZ := by rfl

theorem axisX_finish (h : PadEntry o c) :
    AtWord o c (execute axisX o) 0 6 44 := by
  simp only [axisX,execute_join]
  have x0 := padX_ready h
  have x1 := x0.copy (by decide) (by decide)
  have x2 := x1.copy (by decide) (by decide)
  have x3 := x2.copy (by decide) (by decide)
  have x4 := x3.copy (by decide) (by decide)
  have x5 := x4.copy (by decide) (by decide)
  have x6 := x5.copy (by decide) (by decide)
  exact x6

theorem axisY_finish (h : PadEntry o c) (a : AtWord o c s 0 6 44) :
    AtWord o c (execute axisY s) 6 6 80 := by
  simp only [axisY,execute_join]
  have x0 := padY_ready h a
  have x1 := x0.copy (by decide) (by decide)
  have x2 := x1.copy (by decide) (by decide)
  have x3 := x2.copy (by decide) (by decide)
  have x4 := x3.copy (by decide) (by decide)
  have x5 := x4.copy (by decide) (by decide)
  have x6 := x5.copy (by decide) (by decide)
  exact x6

theorem axisZ_finish (h : PadEntry o c) (a : AtWord o c s 6 6 80) :
    AtWord o c (execute axisZ s) 12 6 98 := by
  simp only [axisZ,execute_join]
  have x0 := padZ_ready h a
  have x1 := x0.zero (by decide)
  have x2 := x1.zero (by decide)
  have x3 := x2.zero (by decide)
  have x4 := x3.zero (by decide)
  have x5 := x4.zero (by decide)
  have x6 := x5.zero (by decide)
  exact x6

theorem pad_finish (h : PadEntry o c) :
    AtWord o c (execute pad o) 12 6 98 := by
  rw [pad_axes,execute_join,execute_join]
  exact axisZ_finish h (axisY_finish h (axisX_finish h))

#print axioms pad_finish

end Crypto.Kzg.Fk20.RISCV64
