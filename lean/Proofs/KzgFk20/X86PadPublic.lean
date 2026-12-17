import Proofs.KzgFk20.X86PadTrace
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
variable {d : Pad} {auth : Authority}

theorem axisX_allowed (h : PadEntry o c) (p : PermittedPad auth c) :
    Grants auth axisX o := by
  have x0 := firstAxis_ready h
  have x1 := x0.copy (by decide) (by decide) 3
  have x2 := x1.copy (by decide) (by decide) 4
  have x3 := x2.copy (by decide) (by decide) 4
  have x4 := x3.copy (by decide) (by decide) 4
  have x5 := x4.copy (by decide) (by decide) 4
  simp only [axisX,grants_append,execute_append]
  exact ⟨⟨⟨⟨⟨⟨firstAxis_grants,x0.copy_allowed p (by decide) (by decide) 3⟩,x1.copy_allowed p (by decide) (by decide) 4⟩,x2.copy_allowed p (by decide) (by decide) 4⟩,x3.copy_allowed p (by decide) (by decide) 4⟩,x4.copy_allowed p (by decide) (by decide) 4⟩,x5.copy_allowed p (by decide) (by decide) 4⟩

theorem axisX_trace (h : PadEntry o c) (g : PadEntry u d) (p : SamePad o u c d) :
    parentTrace axisX o = parentTrace axisX u ∧ (parentTrace axisX o).length = 16 := by
  have x0 := firstAxis_ready h
  have x1 := x0.copy (by decide) (by decide) 3
  have x2 := x1.copy (by decide) (by decide) 4
  have x3 := x2.copy (by decide) (by decide) 4
  have x4 := x3.copy (by decide) (by decide) 4
  have x5 := x4.copy (by decide) (by decide) 4
  have y0 := firstAxis_ready g
  have y1 := y0.copy (by decide) (by decide) 3
  have y2 := y1.copy (by decide) (by decide) 4
  have y3 := y2.copy (by decide) (by decide) 4
  have y4 := y3.copy (by decide) (by decide) 4
  have y5 := y4.copy (by decide) (by decide) 4
  have start := firstAxis_public p.pc h.live g.live
  have e0 := x0.copy_trace y0 p (by decide) 3
  have e1 := x1.copy_trace y1 p (by decide) 4
  have e2 := x2.copy_trace y2 p (by decide) 4
  have e3 := x3.copy_trace y3 p (by decide) 4
  have e4 := x4.copy_trace y4 p (by decide) 4
  have e5 := x5.copy_trace y5 p (by decide) 4
  simp only [axisX,parent_trace_append,execute_append,List.length_append]
  constructor
  · rw [start.1,e0.1, e1.1, e2.1, e3.1, e4.1, e5.1]
  · rw [start.2,e0.2, e1.2, e2.2, e3.2, e4.2, e5.2]
    <;> rfl

theorem axisY_allowed (h : PadEntry o c) (a : AtWord o c s 0 6 71) (p : PermittedPad auth c) :
    Grants auth axisY s := by
  have x0 := secondAxis_ready h a
  have x1 := x0.copy (by decide) (by decide) 3
  have x2 := x1.copy (by decide) (by decide) 4
  have x3 := x2.copy (by decide) (by decide) 4
  have x4 := x3.copy (by decide) (by decide) 4
  have x5 := x4.copy (by decide) (by decide) 4
  simp only [axisY,grants_append,execute_append]
  exact ⟨⟨⟨⟨⟨⟨secondAxis_grants,x0.copy_allowed p (by decide) (by decide) 3⟩,x1.copy_allowed p (by decide) (by decide) 4⟩,x2.copy_allowed p (by decide) (by decide) 4⟩,x3.copy_allowed p (by decide) (by decide) 4⟩,x4.copy_allowed p (by decide) (by decide) 4⟩,x5.copy_allowed p (by decide) (by decide) 4⟩

theorem axisY_trace (h : PadEntry o c) (g : PadEntry u d) (a : AtWord o c s 0 6 71) (b : AtWord u d t 0 6 71) (p : SamePad o u c d) :
    parentTrace axisY s = parentTrace axisY t ∧ (parentTrace axisY s).length = 14 := by
  have x0 := secondAxis_ready h a
  have x1 := x0.copy (by decide) (by decide) 3
  have x2 := x1.copy (by decide) (by decide) 4
  have x3 := x2.copy (by decide) (by decide) 4
  have x4 := x3.copy (by decide) (by decide) 4
  have x5 := x4.copy (by decide) (by decide) 4
  have y0 := secondAxis_ready g b
  have y1 := y0.copy (by decide) (by decide) 3
  have y2 := y1.copy (by decide) (by decide) 4
  have y3 := y2.copy (by decide) (by decide) 4
  have y4 := y3.copy (by decide) (by decide) 4
  have y5 := y4.copy (by decide) (by decide) 4
  have start := secondAxis_public (show s.rip = t.rip by rw [a.pc,b.pc,p.pc]) a.kept.live b.kept.live
  have e0 := x0.copy_trace y0 p (by decide) 3
  have e1 := x1.copy_trace y1 p (by decide) 4
  have e2 := x2.copy_trace y2 p (by decide) 4
  have e3 := x3.copy_trace y3 p (by decide) 4
  have e4 := x4.copy_trace y4 p (by decide) 4
  have e5 := x5.copy_trace y5 p (by decide) 4
  simp only [axisY,parent_trace_append,execute_append,List.length_append]
  constructor
  · rw [start.1,e0.1, e1.1, e2.1, e3.1, e4.1, e5.1]
  · rw [start.2,e0.2, e1.2, e2.2, e3.2, e4.2, e5.2]
    <;> rfl

theorem axisZ_allowed (h : PadEntry o c) (a : AtWord o c s 6 6 128) (p : PermittedPad auth c) :
    Grants auth axisZ s := by
  have x0 := lastAxis_ready h a
  have x1 := x0.zeros
  have x2 := x1.zeros
  have x3 := x2.zeros
  have x4 := x3.zeros
  have x5 := x4.zeros
  simp only [axisZ,grants_append,execute_append]
  exact ⟨⟨⟨⟨⟨⟨lastAxis_grants,x0.clear_allowed p (by decide)⟩,x1.clear_allowed p (by decide)⟩,x2.clear_allowed p (by decide)⟩,x3.clear_allowed p (by decide)⟩,x4.clear_allowed p (by decide)⟩,x5.clear_allowed p (by decide)⟩

theorem axisZ_trace (h : PadEntry o c) (g : PadEntry u d) (a : AtWord o c s 6 6 128) (b : AtWord u d t 6 6 128) (p : SamePad o u c d) :
    parentTrace axisZ s = parentTrace axisZ t ∧ (parentTrace axisZ s).length = 14 := by
  have x0 := lastAxis_ready h a
  have x1 := x0.zeros
  have x2 := x1.zeros
  have x3 := x2.zeros
  have x4 := x3.zeros
  have x5 := x4.zeros
  have y0 := lastAxis_ready g b
  have y1 := y0.zeros
  have y2 := y1.zeros
  have y3 := y2.zeros
  have y4 := y3.zeros
  have y5 := y4.zeros
  have start := lastAxis_public (show s.rip = t.rip by rw [a.pc,b.pc,p.pc]) a.kept.live b.kept.live
  have e0 := x0.clear_trace y0 p
  have e1 := x1.clear_trace y1 p
  have e2 := x2.clear_trace y2 p
  have e3 := x3.clear_trace y3 p
  have e4 := x4.clear_trace y4 p
  have e5 := x5.clear_trace y5 p
  simp only [axisZ,parent_trace_append,execute_append,List.length_append]
  constructor
  · rw [start.1,e0.1, e1.1, e2.1, e3.1, e4.1, e5.1]
  · rw [start.2,e0.2, e1.2, e2.2, e3.2, e4.2, e5.2]
    <;> rfl

theorem pad_allowed (h : PadEntry o c) (p : PermittedPad auth c) : Grants auth pad o := by
  have a := axisX_finish h
  have b := axisY_finish h a
  simp only [pad_axes,grants_append,execute_append]
  exact ⟨⟨axisX_allowed h p,axisY_allowed h a p⟩,axisZ_allowed h b p⟩

theorem pad_trace (h : PadEntry o c) (g : PadEntry u d) (p : SamePad o u c d) :
    parentTrace pad o = parentTrace pad u ∧ (parentTrace pad o).length = 44 := by
  have a := axisX_finish h
  have b := axisX_finish g
  have x := axisX_trace h g p
  have y := axisY_trace h g a b p
  have z := axisZ_trace h g (axisY_finish h a) (axisY_finish g b) p
  simp only [pad_axes,parent_trace_append,execute_append,List.length_append]
  constructor
  · rw [x.1,y.1,z.1]
  · rw [x.2,y.2,z.2]

#print axioms pad_trace

end Crypto.Kzg.Fk20.X86_64
