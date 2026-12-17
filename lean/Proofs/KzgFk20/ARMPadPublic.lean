import Proofs.KzgFk20.ARMPadTrace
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
variable {d : Pad}

theorem axisX_trace (h : PadEntry o c) (g : PadEntry u d) (p : SamePad o u c d) :
    decodedEvents axisX o = decodedEvents axisX u ∧ (decodedEvents axisX o).length = 11 := by
  have x0 := firstAxis_ready h
  have x1 := x0.copy p.left (by decide) (by decide)
  have x2 := x1.copy p.left (by decide) (by decide)
  have y0 := firstAxis_ready g
  have y1 := y0.copy p.right (by decide) (by decide)
  have y2 := y1.copy p.right (by decide) (by decide)
  have start := firstAxis_public p.pc p.sp
  have e0 := x0.copy_trace y0 p (by decide) (by decide)
  have e1 := x1.copy_trace y1 p (by decide) (by decide)
  have e2 := x2.copy_trace y2 p (by decide) (by decide)
  simp only [axisX,Crypto.HMACSHA256.ARM64.decodedEvents_append,run_append,List.length_append]
  constructor
  · rw [start.1,e0.1, e1.1, e2.1]
  · rw [start.2,e0.2, e1.2, e2.2]
    <;> rfl

theorem axisY_trace (h : PadEntry o c) (g : PadEntry u d) (a : AtWord o c s 0 6 44) (b : AtWord u d t 0 6 44) (p : SamePad o u c d) :
    decodedEvents axisY s = decodedEvents axisY t ∧ (decodedEvents axisY s).length = 9 := by
  have x0 := secondAxis_ready h a
  have x1 := x0.copy p.left (by decide) (by decide)
  have x2 := x1.copy p.left (by decide) (by decide)
  have y0 := secondAxis_ready g b
  have y1 := y0.copy p.right (by decide) (by decide)
  have y2 := y1.copy p.right (by decide) (by decide)
  have start := secondAxis_public (show s.pc = t.pc by rw [a.pc,b.pc,p.pc]) (show s.sp = t.sp by rw [a.kept.r0,b.kept.r0,p.sp])
  have e0 := x0.copy_trace y0 p (by decide) (by decide)
  have e1 := x1.copy_trace y1 p (by decide) (by decide)
  have e2 := x2.copy_trace y2 p (by decide) (by decide)
  simp only [axisY,Crypto.HMACSHA256.ARM64.decodedEvents_append,run_append,List.length_append]
  constructor
  · rw [start.1,e0.1, e1.1, e2.1]
  · rw [start.2,e0.2, e1.2, e2.2]
    <;> rfl

theorem axisZ_trace (h : PadEntry o c) (g : PadEntry u d) (a : AtWord o c s 6 6 80) (b : AtWord u d t 6 6 80) (p : SamePad o u c d) :
    decodedEvents axisZ s = decodedEvents axisZ t ∧ (decodedEvents axisZ s).length = 4 := by
  have x0 := lastAxis_ready h a
  have x1 := x0.zeros p.left (by decide)
  have x2 := x1.zeros p.left (by decide)
  have y0 := lastAxis_ready g b
  have y1 := y0.zeros p.right (by decide)
  have y2 := y1.zeros p.right (by decide)
  have start := lastAxis_public (show s.pc = t.pc by rw [a.pc,b.pc,p.pc]) (show s.sp = t.sp by rw [a.kept.r0,b.kept.r0,p.sp])
  have e0 := x0.clear_trace y0 p (by decide)
  have e1 := x1.clear_trace y1 p (by decide)
  have e2 := x2.clear_trace y2 p (by decide)
  simp only [axisZ,Crypto.HMACSHA256.ARM64.decodedEvents_append,run_append,List.length_append]
  constructor
  · rw [start.1,e0.1, e1.1, e2.1]
  · rw [start.2,e0.2, e1.2, e2.2]
    <;> rfl

theorem pad_trace (h : PadEntry o c) (g : PadEntry u d) (p : SamePad o u c d) :
    decodedEvents pad o = decodedEvents pad u ∧ (decodedEvents pad o).length = 24 := by
  have a := axisX_finish h p.left
  have b := axisX_finish g p.right
  have x := axisX_trace h g p
  have y := axisY_trace h g a b p
  have z := axisZ_trace h g (axisY_finish h a p.left) (axisY_finish g b p.right) p
  simp only [pad_axes,Crypto.HMACSHA256.ARM64.decodedEvents_append,run_append,List.length_append]
  constructor
  · rw [x.1,y.1,z.1]
  · rw [x.2,y.2,z.2]

#print axioms pad_trace

end Crypto.Kzg.Fk20.ARM64
