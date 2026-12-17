import Proofs.KzgBatchInverse.ARMRegisters
import Proofs.KzgG1Fft.ARMCapture

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.ARM64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Cursor (word)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Crypto.Kzg.BatchInverse (Outside)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read caller_region_write caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_outside frameMem)
variable {c : Context}

abbrev Context.Path (c : Context) := Crypto.ARM64.Linked.LinkedExecution (imageAt c.base)

structure Ready (c : Context) (s : State) : Prop where
  layout : Layout c.req c.frame
  code : (wrapper c.base).CodeLoaded s.mem
  read : ∀ p, available c.req c.frame p → s.mem.canRead p 1 = true
  write : ∀ p, c.req.writable p ∨ c.frame.area.Contains p → s.mem.canWrite p 1 = true

theorem Ready.saveArea {s : State} (h : Ready c s) (p : Address) (hp : c.frame.savedArea.Contains p) :
    c.frame.area.Contains p := h.layout.saved p hp

theorem saved_frame (s : State) (space : (layoutAt s).Good) :
    Outside (layoutAt s).savedArea s.mem (frameMem s 96#64) := by
  have fits : (layoutAt s).bytes - (layoutAt s).saved + (layoutAt s).saved ≤ (layoutAt s).bytes := by
    simp only [layoutAt,Stack.bytes]
    decide
  have v : (layoutAt s).savedArea.Valid := space.extent _ _ fits
  intro p away
  have delta := caller_outside_delta _ v p away
  rw [space.saved_eq] at delta
  exact writeWords_outside _ _ _ 12 p delta


theorem Ready.outside (h : Ready c c.entry) : Outside c.frame.area (view c.entry) (savedMemory c.entry) :=
  (saved_frame _ h.layout.good).widen h.saveArea

theorem Ready.stackAligned (h : Ready c c.entry) : c.entry.spAligned = true := by
  apply beq_iff_eq.mpr
  apply BatchInverse.ARM64.mask_of_aligned
  have eq := h.layout.stack
  change (c.entry.sp - 416#64).toNat % 16 = 0 at eq
  simp only [BitVec.toNat_sub,BitVec.toNat_ofNat] at eq
  omega

theorem Ready.frameAligned (h : Ready c c.entry) :
    (c.entry.sp - 96#64) &&& 15#64 = 0#64 := by
  apply BatchInverse.ARM64.mask_of_aligned
  have eq := h.layout.stack
  change (c.entry.sp - 416#64).toNat % 16 = 0 at eq
  simp only [BitVec.toNat_sub,BitVec.toNat_ofNat] at eq ⊢
  omega

theorem Ready.saveWrite (h : Ready c c.entry) (j : Fin 12) :
    c.entry.mem.canWrite (c.entry.sp - 96#64 + BitVec.ofNat 64 (8 * j.val)) 8 = true := by
  have w := caller_region_write _ _ (save_valid h.layout.good)
    (fun p hp => h.write p (.inr (h.saveArea p hp))) (8*j.val) 8 (by change 8*j.val+8 ≤ 96;omega)
  rw [h.layout.good.saved_eq] at w
  exact w


theorem Ready.countRead (h : Ready c c.entry) :
    (savedMemory c.entry).canRead c.req.count 8 = true := by
  have a := caller_region_read _ _ h.layout.valid.length (fun p hp => h.read p (.inl (.inl (.inr hp)))) 0 8 le_rfl
  rw [show BitVec.ofNat 64 0 = 0#64 by rfl,BitVec.add_zero] at a
  unfold savedMemory frameMem
  exact writeWords_canRead _ _ _ _ _ _ a

theorem Ready.reserve (h : Ready c c.entry) (alive : Live c.entry) :
    c.Path c.entry (entryEvents c) (captured c) ∧ Initialized c (captured c) ∧
    Outside c.frame.area (view c.entry) (view (captured c)) := by
  have e := initial_effect c alive h.stackAligned h.frameAligned h.saveWrite h.countRead
  refine ⟨?_,e,by rw [e.memory];exact h.outside⟩
  have site : c.base = c.base + BitVec.ofNat 64 0 := by simp
  have r := h
  exact segment fragments.setupOK site r.code e.live

#print axioms Ready.reserve

end Crypto.Kzg.G1Fft.ARM64
