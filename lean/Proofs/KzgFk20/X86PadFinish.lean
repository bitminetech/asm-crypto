import Proofs.KzgFk20.X86PadStep
import Proofs.KzgFk20.PadSpec
import Proofs.BlsG1Mul.X86InfinityTrace

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.X86_64
open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace observes_eq parent_trace_append)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : Cpu} {c : Pad} {i j k off : Nat}

def axisX := firstAxis ++ (copyWord (word 0) 3) ++ (copyWord (word 8) 4) ++ (copyWord (word 16) 4) ++ (copyWord (word 24) 4) ++ (copyWord (word 32) 4) ++ (copyWord (word 40) 4)

def axisY := secondAxis ++ (copyWord (word 0) 3) ++ (copyWord (word 8) 4) ++ (copyWord (word 16) 4) ++ (copyWord (word 24) 4) ++ (copyWord (word 32) 4) ++ (copyWord (word 40) 4)

def axisZ := lastAxis ++ zeroWord ++ zeroWord ++ zeroWord ++ zeroWord ++ zeroWord ++ zeroWord

theorem pad_axes : pad = axisX ++ axisY ++ axisZ := by decide +kernel

theorem axisX_finish (h : PadEntry o c) :
    AtWord o c (execute axisX o) 0 6 71 := by
  simp only [axisX,execute_append]
  have x0 := firstAxis_ready h
  have x1 := x0.copy (by decide) (by decide) 3
  have x2 := x1.copy (by decide) (by decide) 4
  have x3 := x2.copy (by decide) (by decide) 4
  have x4 := x3.copy (by decide) (by decide) 4
  have x5 := x4.copy (by decide) (by decide) 4
  have x6 := x5.copy (by decide) (by decide) 4
  exact x6

theorem axisY_finish (h : PadEntry o c) (a : AtWord o c s 0 6 71) :
    AtWord o c (execute axisY s) 6 6 128 := by
  simp only [axisY,execute_append]
  have x0 := secondAxis_ready h a
  have x1 := x0.copy (by decide) (by decide) 3
  have x2 := x1.copy (by decide) (by decide) 4
  have x3 := x2.copy (by decide) (by decide) 4
  have x4 := x3.copy (by decide) (by decide) 4
  have x5 := x4.copy (by decide) (by decide) 4
  have x6 := x5.copy (by decide) (by decide) 4
  exact x6

theorem axisZ_finish (h : PadEntry o c) (a : AtWord o c s 6 6 128) :
    AtWord o c (execute axisZ s) 12 6 176 := by
  simp only [axisZ,execute_append]
  have x0 := lastAxis_ready h a
  have x1 := x0.zeros
  have x2 := x1.zeros
  have x3 := x2.zeros
  have x4 := x3.zeros
  have x5 := x4.zeros
  have x6 := x5.zeros
  exact x6

theorem pad_finish (h : PadEntry o c) :
    AtWord o c (execute pad o) 12 6 176 := by
  rw [pad_axes,execute_append,execute_append]
  exact axisZ_finish h (axisY_finish h (axisX_finish h))

#print axioms pad_finish

end Crypto.Kzg.Fk20.X86_64
