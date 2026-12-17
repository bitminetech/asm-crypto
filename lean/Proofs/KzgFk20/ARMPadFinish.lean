import Proofs.KzgFk20.ARMPadStep
import Proofs.KzgFk20.PadSpec

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : State} {c : Pad} {i j k off : Nat}

def axisX := firstAxis ++ copyPair ++ copyPair ++ copyPair

def axisY := secondAxis ++ copyPair ++ copyPair ++ copyPair

def axisZ := lastAxis ++ zeroPair ++ zeroPair ++ zeroPair

theorem pad_axes : pad = axisX ++ axisY ++ axisZ := by decide +kernel

theorem axisX_finish (h : PadEntry o c) (rights : c.Rights) :
    AtWord o c (runDecoded axisX o) 0 6 44 := by
  simp only [axisX,run_append]
  have x0 := firstAxis_ready h
  have x1 := x0.copy rights (by decide) (by decide)
  have x2 := x1.copy rights (by decide) (by decide)
  have x3 := x2.copy rights (by decide) (by decide)
  exact x3

theorem axisY_finish (h : PadEntry o c) (a : AtWord o c s 0 6 44) (rights : c.Rights) :
    AtWord o c (runDecoded axisY s) 6 6 80 := by
  simp only [axisY,run_append]
  have x0 := secondAxis_ready h a
  have x1 := x0.copy rights (by decide) (by decide)
  have x2 := x1.copy rights (by decide) (by decide)
  have x3 := x2.copy rights (by decide) (by decide)
  exact x3

theorem axisZ_finish (h : PadEntry o c) (a : AtWord o c s 6 6 80) (rights : c.Rights) :
    AtWord o c (runDecoded axisZ s) 12 6 96 := by
  simp only [axisZ,run_append]
  have x0 := lastAxis_ready h a
  have x1 := x0.zeros rights (by decide)
  have x2 := x1.zeros rights (by decide)
  have x3 := x2.zeros rights (by decide)
  exact x3

theorem pad_finish (h : PadEntry o c) (rights : c.Rights) :
    AtWord o c (runDecoded pad o) 12 6 96 := by
  rw [pad_axes,run_append,run_append]
  exact axisZ_finish h (axisY_finish h (axisX_finish h rights) rights) rights

#print axioms pad_finish

end Crypto.Kzg.Fk20.ARM64
