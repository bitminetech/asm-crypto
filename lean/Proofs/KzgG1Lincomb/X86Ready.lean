import Proofs.KzgBatchInverse.X86Rights
import Proofs.KzgG1Lincomb.X86Capture

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.X86_64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)

open Crypto.Kzg.BatchInverse (Outside)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read caller_region_write caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_outside frameMem)
variable {c : Context}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (DataByte byteView)
open Crypto.Poly1305.X86_64 (DataGrants step_add_operand)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
abbrev Context.Path (c : Context) := Crypto.X86_64.Linked.LinkedReplay (mainFamily c.adx c.base) c.auth

structure Ready (c : Context) (s : Cpu) : Prop where
  layout : Layout c.req c.frame
  code : Crypto.X86_64.FieldReplay.loaded (instructions c.adx) c.base s
  rights : Crypto.Poly1305.X86_64.CodeAuthority (instructions c.adx) c.base c.auth
  read : ∀ p, available c.req c.frame p → canonical p = true ∧ c.auth.readable p
  write : ∀ p, c.req.writable p ∨ c.frame.area.Contains p → canonical p = true ∧ c.auth.writable p

theorem Ready.saveArea {s : Cpu} (h : Ready c s) (p : Address) (hp : c.frame.savedArea.Contains p) :
    c.frame.area.Contains p := h.layout.saved p hp

theorem saved_frame (s : Cpu) (space : FrameFit (layoutAt s)) :
    Outside (layoutAt s).savedArea (byteView s.mem) (byteView (pushedMemory s 6)) := by
  have fits : (layoutAt s).bytes - (layoutAt s).saved + (layoutAt s).saved ≤ (layoutAt s).bytes := by
    simp only [layoutAt,Stack.bytes]
    decide
  have v : (layoutAt s).savedArea.Valid := space.extent _ _ fits
  intro p away
  have delta := caller_outside_delta _ v p away
  rw [space.saved_eq] at delta
  have eq := Crypto.HMACSHA256.X86_64.frame_saved_outside .entry s p delta
  rw [Crypto.HMACSHA256.X86_64.frame_saved_memory] at eq
  simp only [byteView,Arm64.Memory.ofFn,eq]


theorem Ready.outside (h : Ready c c.entry) : Outside c.frame.area (view c.entry) (savedMemory c.entry) :=
  (saved_frame _ h.layout.good).widen h.saveArea


open Crypto.Kzg.BatchInverse (load_same)

theorem Ready.headers (h : Ready c c.entry) (input : c.req.Inputs (view c.entry)) :
    (savedMemory c.entry).read64 c.req.count = word c.req.n ∧
    (savedMemory c.entry).read64 c.req.work = word c.req.size := by
  have n := load_same _ h.layout.valid.length 0 le_rfl
    (fun p hp => h.outside p (h.layout.apart p (.inl (.inr (.inr hp)))))
  have size := load_same _ h.layout.valid.scratch 0 h.layout.valid.header
    (fun p hp => h.outside p (h.layout.apart p (.inr (.inl hp))))
  simp only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at n size
  exact ⟨n.trans input.count,size.trans input.size⟩

#print axioms Ready.headers
end Crypto.Kzg.G1Lincomb.X86_64
