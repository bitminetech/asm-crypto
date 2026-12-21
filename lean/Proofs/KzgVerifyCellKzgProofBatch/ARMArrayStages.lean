import Proofs.KzgVerifyCellKzgProofBatch.ARMArrayFinish
import Proofs.Poly1305.ARM64Init

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Arrays

open Blocks (Context Passed Path)
open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

def withStrides (s : State) := runDecoded strides s
def withPoints (s : State) := runDecoded points (withStrides s)
def withScalars (s : State) := runDecoded scalars (withPoints s)
def cpu (s : State) := runDecoded ops s
def events (s : State) := decodedEvents ops s

theorem cpu_eq (s : State) : cpu s = runDecoded finish (withScalars s) := by
  simp only [cpu,ops,withScalars,withPoints,withStrides,run_append]

structure Start (c : Context) (l : Layout) (v : Input) (s t : State) : Prop where
  passed : Passed c l v s t
  grants : Writable t

variable {c : Context} {l : Layout} {v : Input} {u s t : State}

theorem Start.sizes (_h : Start c l v u s) :
    Keep s (withStrides s) ∧ (withStrides s).mem = s.mem ∧ (withStrides s).pc = s.pc + 20#64 ∧
    (withStrides s).readReg64 .x9 = s.readReg64 .x24 + 278528#64 ∧
    (withStrides s).readReg64 .x10 = s.readReg64 .x26 <<< 3 ∧
    (withStrides s).readReg64 .x11 = s.readReg64 .x26 <<< 5 ∧
    (withStrides s).readReg64 .x12 = 144#64 * s.readReg64 .x26 := by
  exact strides_effect s

theorem Start.firstWrite (h : Start c l v u s) : Writable (withStrides s) := by
  obtain ⟨keep,mem,_⟩ := h.sizes
  obtain ⟨align,access⟩ := h.grants
  constructor
  · simpa only [State.spAligned,keep.1] using (show s.spAligned = true from align)
  · rw [mem,keep.1]
    exact access

theorem Start.points (h : Start c l v u s) :
    Keep (withStrides s) (withPoints s) ∧ (withPoints s).mem = pointMemory (withStrides s) ∧ (withPoints s).pc = (withStrides s).pc + 36#64 ∧
    (withPoints s).readReg64 .x11 = (withStrides s).readReg64 .x11 ∧
    (withPoints s).readReg64 .x9 = (withStrides s).readReg64 .x9 + (withStrides s).readReg64 .x10 + (withStrides s).readReg64 .x10 + (withStrides s).readReg64 .x12 + (withStrides s).readReg64 .x12 := by
  exact points_effect (withStrides s) h.firstWrite

theorem Start.secondWrite (h : Start c l v u s) : Writable (withPoints s) := by
  obtain ⟨keep,mem,_⟩ := h.points
  obtain ⟨align,access⟩ := h.firstWrite
  constructor
  · simpa only [State.spAligned,keep.1] using (show (withStrides s).spAligned = true from align)
  · rw [mem,keep.1]
    simp only [pointMemory,canWrite_write64]
    exact access

theorem Start.scalars (h : Start c l v u s) :
    Keep (withPoints s) (withScalars s) ∧ (withScalars s).mem = scalarMemory (withPoints s) ∧ (withScalars s).pc = (withPoints s).pc + 40#64 ∧
    (withScalars s).readReg64 .x9 = (withPoints s).readReg64 .x9 + ((withPoints s).readReg64 .x26 <<< 11) + (withPoints s).readReg64 .x11 + (withPoints s).readReg64 .x11 + (withPoints s).readReg64 .x11 + (withPoints s).readReg64 .x11 := by
  exact scalars_effect (withPoints s) h.secondWrite

theorem Start.lastWrite (h : Start c l v u s) : Writable (withScalars s) := by
  obtain ⟨keep,mem,_⟩ := h.scalars
  obtain ⟨align,access⟩ := h.secondWrite
  constructor
  · simpa only [State.spAligned,keep.1] using (show (withPoints s).spAligned = true from align)
  · rw [mem,keep.1]
    simp only [scalarMemory,canWrite_write64]
    exact access

theorem Start.finish (h : Start c l v u s) :
    Keep (withScalars s) (cpu s) ∧ (cpu s).pc = (withScalars s).pc + 24#64 ∧
    (cpu s).readReg64 .x27 = 0 ∧
    (cpu s).mem = lastMemory (withScalars s) := by
  rw [cpu_eq]
  exact finish_effect (withScalars s) h.lastWrite

attribute [local irreducible] withStrides withPoints withScalars

theorem Start.keep (h : Start c l v u s) : Keep s (cpu s) :=
  ((h.sizes.1.trans h.points.1).trans h.scalars.1).trans h.finish.1

theorem Start.loop (h : Start c l v u s) : (cpu s).pc = c.base + 292#64 := by
  rw [h.finish.2.1,h.scalars.2.2.1,h.points.2.2.1,h.sizes.2.2.1,h.passed.pc]
  simp only [BitVec.add_assoc]
  rfl

theorem Start.path (h : Start c l v u s) : Path c s (events s) (cpu s) :=
  replay h.passed (h.keep.2.2.2.2.2.2.2.2.2.trans h.passed.kept.live)

#print axioms Start.keep
#print axioms Start.loop
#print axioms Start.path
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Arrays
