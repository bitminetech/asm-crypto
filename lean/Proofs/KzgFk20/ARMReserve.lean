import Proofs.KzgFk20.ARMExit
import Proofs.KzgFk20.ARMCapture
import Proofs.KzgBatchInverse.ARMRegisters
import Proofs.KzgFk20.ARMCalls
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

open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset caller_region_write)
open Crypto.Kzg.BatchInverse (Stack Outside)
open Crypto.Kzg.G1Lincomb (FrameFit)
open Crypto.HMACSHA256.ARM64 (writeWords_outside frameMem)

namespace Session
variable {w : Session} {b b' : Bool}

structure Initial (w : Session) (b : Bool) (s : State) : Prop where
  site : s.pc = w.base
  frame : w.frame = layoutAt s
  request : w.req = request s
  live : s.status = .Running
  ready : w.Ready b s

theorem Initial.layout (h : w.Initial b s) : Layout w.req (layoutAt s) := h.frame ▸ w.layout

theorem Initial.saveArea (h : w.Initial b s) (p : BitVec 64) (hp : (layoutAt s).savedArea.Contains p) :
    w.frame.area.Contains p := w.layout.saved p (by rw [h.frame];exact hp)

theorem saved_frame (s : State) (space : FrameFit (layoutAt s)) :
    Outside (layoutAt s).savedArea s.mem (frameMem s 96#64) := by
  have fits : (layoutAt s).bytes - (layoutAt s).saved + (layoutAt s).saved ≤ (layoutAt s).bytes := by
    simp only [layoutAt,Stack.bytes]
    decide
  have v : (layoutAt s).savedArea.Valid := space.extent _ _ fits
  intro p away
  have delta := caller_outside_delta _ v p away
  rw [space.saved_eq] at delta
  exact writeWords_outside _ _ _ 12 p delta



theorem Initial.outside (h : w.Initial b s) : Outside w.frame.area (view s) (savedMemory s) :=
  (saved_frame _ h.layout.good).widen h.saveArea

theorem Initial.stackAligned (h : w.Initial b s) : s.spAligned = true := by
  apply beq_iff_eq.mpr
  apply BatchInverse.ARM64.mask_of_aligned
  have eq := h.layout.stack
  change (s.sp - 96#64).toNat % 16 = 0 at eq
  simp only [BitVec.toNat_sub,BitVec.toNat_ofNat] at eq
  omega

theorem Initial.frameAligned (h : w.Initial b s) :
    (s.sp - 96#64) &&& 15#64 = 0#64 := by
  apply BatchInverse.ARM64.mask_of_aligned
  have eq := h.layout.stack
  change (s.sp - 96#64).toNat % 16 = 0 at eq
  simp only [BitVec.toNat_sub,BitVec.toNat_ofNat] at eq ⊢
  omega

theorem Initial.saveWrite (h : w.Initial b s) (j : Fin 12) :
    s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * j.val)) 8 = true := by
  have w := caller_region_write _ _ (save_valid h.layout.good)
    (fun p hp => h.ready.write p (.inr (h.saveArea p hp))) (8*j.val) 8 (by change 8*j.val+8 ≤ 96;omega)
  rw [h.layout.good.saved_eq] at w
  exact w


def captured (s : State) := runDecoded capture s
def entryEvents (s : State) := decodedEvents capture s

theorem Initial.reserve (h : w.Initial b s) :
    w.Parent b s (entryEvents s) (captured s) ∧
    Initialized s (captured s) ∧ w.Ready b (captured s) ∧
    Outside w.frame.area (view s) (view (captured s)) := by
  have init := initial_effect s h.stackAligned h.frameAligned h.saveWrite
  have checked := fragments.setupOK
  rw [setup_split] at checked
  have path := h.ready.path checked (by simp [h.site,word]) (init.live.trans h.live)
  refine ⟨path,init,h.ready.keep path,?_⟩
  have equal : view (captured s) = savedMemory s := by
    unfold view captured
    rw [init.memory];rfl
  rw [equal]
  exact h.outside

theorem Initial.held (h : w.Initial b s) (init : Initialized s t) : Held w.req w.frame t := by
  rw [h.frame,h.request]
  exact ⟨init.stack,(init.live.trans h.live),init.settings,init.coeff,init.work,init.result,init.proofs⟩

#print axioms Initial.reserve

end Session

end Crypto.Kzg.Fk20.ARM64
