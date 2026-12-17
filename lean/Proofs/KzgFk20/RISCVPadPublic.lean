import Proofs.KzgFk20.RISCVPadTrace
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
variable {d : Pad}

theorem axisX_allowed (h : PadEntry o c) (p : PermittedPad c) :
    DataGrants axisX o := by
  have x0 := padX_ready h
  have x1 := x0.copy (by decide) (by decide)
  have x2 := x1.copy (by decide) (by decide)
  have x3 := x2.copy (by decide) (by decide)
  have x4 := x3.copy (by decide) (by decide)
  have x5 := x4.copy (by decide) (by decide)
  simp only [axisX,Crypto.X25519.Invert.RISCV64.dataGrants_append,execute_join]
  exact ⟨⟨⟨⟨⟨⟨padX_grants,x0.copy_allowed p (by decide) (by decide)⟩,x1.copy_allowed p (by decide) (by decide)⟩,x2.copy_allowed p (by decide) (by decide)⟩,x3.copy_allowed p (by decide) (by decide)⟩,x4.copy_allowed p (by decide) (by decide)⟩,x5.copy_allowed p (by decide) (by decide)⟩

theorem axisX_trace (h : PadEntry o c) (g : PadEntry u d) (p : SamePad o u c d) :
    observations axisX o = observations axisX u ∧ (observations axisX o).length = 44 := by
  have x0 := padX_ready h
  have x1 := x0.copy (by decide) (by decide)
  have x2 := x1.copy (by decide) (by decide)
  have x3 := x2.copy (by decide) (by decide)
  have x4 := x3.copy (by decide) (by decide)
  have x5 := x4.copy (by decide) (by decide)
  have y0 := padX_ready g
  have y1 := y0.copy (by decide) (by decide)
  have y2 := y1.copy (by decide) (by decide)
  have y3 := y2.copy (by decide) (by decide)
  have y4 := y3.copy (by decide) (by decide)
  have y5 := y4.copy (by decide) (by decide)
  have start := padX_public p.pc
  have e0 := x0.copy_trace y0 p (by decide)
  have e1 := x1.copy_trace y1 p (by decide)
  have e2 := x2.copy_trace y2 p (by decide)
  have e3 := x3.copy_trace y3 p (by decide)
  have e4 := x4.copy_trace y4 p (by decide)
  have e5 := x5.copy_trace y5 p (by decide)
  simp only [axisX,Crypto.X25519.Invert.RISCV64.observations_append,execute_join,List.length_append]
  constructor
  · rw [start.1,e0.1, e1.1, e2.1, e3.1, e4.1, e5.1]
  · rw [start.2,e0.2, e1.2, e2.2, e3.2, e4.2, e5.2]
    <;> rfl

theorem axisY_allowed (h : PadEntry o c) (a : AtWord o c s 0 6 44) (p : PermittedPad c) :
    DataGrants axisY s := by
  have x0 := padY_ready h a
  have x1 := x0.copy (by decide) (by decide)
  have x2 := x1.copy (by decide) (by decide)
  have x3 := x2.copy (by decide) (by decide)
  have x4 := x3.copy (by decide) (by decide)
  have x5 := x4.copy (by decide) (by decide)
  simp only [axisY,Crypto.X25519.Invert.RISCV64.dataGrants_append,execute_join]
  exact ⟨⟨⟨⟨⟨⟨padY_grants,x0.copy_allowed p (by decide) (by decide)⟩,x1.copy_allowed p (by decide) (by decide)⟩,x2.copy_allowed p (by decide) (by decide)⟩,x3.copy_allowed p (by decide) (by decide)⟩,x4.copy_allowed p (by decide) (by decide)⟩,x5.copy_allowed p (by decide) (by decide)⟩

theorem axisY_trace (h : PadEntry o c) (g : PadEntry u d) (a : AtWord o c s 0 6 44) (b : AtWord u d t 0 6 44) (p : SamePad o u c d) :
    observations axisY s = observations axisY t ∧ (observations axisY s).length = 41 := by
  have x0 := padY_ready h a
  have x1 := x0.copy (by decide) (by decide)
  have x2 := x1.copy (by decide) (by decide)
  have x3 := x2.copy (by decide) (by decide)
  have x4 := x3.copy (by decide) (by decide)
  have x5 := x4.copy (by decide) (by decide)
  have y0 := padY_ready g b
  have y1 := y0.copy (by decide) (by decide)
  have y2 := y1.copy (by decide) (by decide)
  have y3 := y2.copy (by decide) (by decide)
  have y4 := y3.copy (by decide) (by decide)
  have y5 := y4.copy (by decide) (by decide)
  have start := padY_public (show s.pc = t.pc by rw [a.pc,b.pc,p.pc])
  have e0 := x0.copy_trace y0 p (by decide)
  have e1 := x1.copy_trace y1 p (by decide)
  have e2 := x2.copy_trace y2 p (by decide)
  have e3 := x3.copy_trace y3 p (by decide)
  have e4 := x4.copy_trace y4 p (by decide)
  have e5 := x5.copy_trace y5 p (by decide)
  simp only [axisY,Crypto.X25519.Invert.RISCV64.observations_append,execute_join,List.length_append]
  constructor
  · rw [start.1,e0.1, e1.1, e2.1, e3.1, e4.1, e5.1]
  · rw [start.2,e0.2, e1.2, e2.2, e3.2, e4.2, e5.2]
    <;> rfl

theorem axisZ_allowed (h : PadEntry o c) (a : AtWord o c s 6 6 80) (p : PermittedPad c) :
    DataGrants axisZ s := by
  have x0 := padZ_ready h a
  have x1 := x0.zero (by decide)
  have x2 := x1.zero (by decide)
  have x3 := x2.zero (by decide)
  have x4 := x3.zero (by decide)
  have x5 := x4.zero (by decide)
  simp only [axisZ,Crypto.X25519.Invert.RISCV64.dataGrants_append,execute_join]
  exact ⟨⟨⟨⟨⟨⟨padZ_grants,x0.clear_allowed p (by decide)⟩,x1.clear_allowed p (by decide)⟩,x2.clear_allowed p (by decide)⟩,x3.clear_allowed p (by decide)⟩,x4.clear_allowed p (by decide)⟩,x5.clear_allowed p (by decide)⟩

theorem axisZ_trace (h : PadEntry o c) (g : PadEntry u d) (a : AtWord o c s 6 6 80) (b : AtWord u d t 6 6 80) (p : SamePad o u c d) :
    observations axisZ s = observations axisZ t ∧ (observations axisZ s).length = 26 := by
  have x0 := padZ_ready h a
  have x1 := x0.zero (by decide)
  have x2 := x1.zero (by decide)
  have x3 := x2.zero (by decide)
  have x4 := x3.zero (by decide)
  have x5 := x4.zero (by decide)
  have y0 := padZ_ready g b
  have y1 := y0.zero (by decide)
  have y2 := y1.zero (by decide)
  have y3 := y2.zero (by decide)
  have y4 := y3.zero (by decide)
  have y5 := y4.zero (by decide)
  have start := padZ_public (show s.pc = t.pc by rw [a.pc,b.pc,p.pc])
  have e0 := x0.clear_trace y0 p
  have e1 := x1.clear_trace y1 p
  have e2 := x2.clear_trace y2 p
  have e3 := x3.clear_trace y3 p
  have e4 := x4.clear_trace y4 p
  have e5 := x5.clear_trace y5 p
  simp only [axisZ,Crypto.X25519.Invert.RISCV64.observations_append,execute_join,List.length_append]
  constructor
  · rw [start.1,e0.1, e1.1, e2.1, e3.1, e4.1, e5.1]
  · rw [start.2,e0.2, e1.2, e2.2, e3.2, e4.2, e5.2]
    <;> rfl

theorem pad_allowed (h : PadEntry o c) (p : PermittedPad c) : DataGrants pad o := by
  have a := axisX_finish h
  have b := axisY_finish h a
  simp only [pad_axes,Crypto.X25519.Invert.RISCV64.dataGrants_append,execute_join]
  exact ⟨⟨axisX_allowed h p,axisY_allowed h a p⟩,axisZ_allowed h b p⟩

theorem pad_trace (h : PadEntry o c) (g : PadEntry u d) (p : SamePad o u c d) :
    observations pad o = observations pad u ∧ (observations pad o).length = 111 := by
  have a := axisX_finish h
  have b := axisX_finish g
  have x := axisX_trace h g p
  have y := axisY_trace h g a b p
  have z := axisZ_trace h g (axisY_finish h a) (axisY_finish g b) p
  simp only [pad_axes,Crypto.X25519.Invert.RISCV64.observations_append,execute_join,List.length_append]
  constructor
  · rw [x.1,y.1,z.1]
  · rw [x.2,y.2,z.2]

#print axioms pad_trace

end Crypto.Kzg.Fk20.RISCV64
