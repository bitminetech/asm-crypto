import Proofs.KzgFk20.RISCVExit
import Proofs.KzgFk20.RISCVCapture
import Proofs.KzgFk20.RISCVCalls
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

open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset caller_region_write)
open Crypto.Kzg.BatchInverse (Stack Outside)
open Crypto.Kzg.G1Lincomb (FrameFit)
open Crypto.HMACSHA256.ARM64 (writeWords_outside frameMem)
open Crypto.Baseline (Address)
open Crypto.Secp256k1.PointMul.RISCV64 (liftPoly)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.X25519.Invert.RISCV64 (dataGrants_append)

namespace Session
variable {w : Session} {b b' : Bool}

structure Initial (w : Session) (b : Bool) (s : CPU) : Prop where
  site : s.pc = w.base
  frame : w.frame = layoutAt s
  request : w.req = request s
  live : True
  ready : w.Ready b s

theorem Initial.layout (h : w.Initial b s) : Layout w.req (layoutAt s) := h.frame ▸ w.layout

theorem Initial.saveArea (h : w.Initial b s) (p : BitVec 64) (hp : (layoutAt s).savedArea.Contains p) :
    w.frame.area.Contains p := w.layout.saved p (by rw [h.frame];exact hp)

theorem grants_liftPoly (ops : List Crypto.Poly1305.RISCV64.Op) (s : CPU)
    (data : Crypto.Poly1305.RISCV64.DataGrants ops s) : DataGrants (liftPoly ops) s := by
  induction ops generalizing s with
  | nil => trivial
  | cons op ops ih =>
    exact ⟨data.1, ih _ data.2⟩

theorem save_grants (s : CPU) (canWrite : ∀ j : Fin 13,
    (Access.write (s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * j.val)) .double).permitted s.mem = true) :
    DataGrants saveCode s := by
  apply grants_liftPoly
  apply Crypto.Poly1305.RISCV64.data_grants_of_events
  rw [Crypto.Poly1305.RISCV64.caller_enter_data]
  intro access present
  obtain ⟨slot, inside, rfl⟩ := List.mem_map.mp present
  have bounds : ∀ slot ∈ frameSlots, slot.index < 13 := by decide +kernel
  have addr : Crypto.Poly1305.RISCV64.reservedStack s 0 + Crypto.Poly1305.RISCV64.savedOffset 0 slot =
      s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * slot.index) := by
    unfold Crypto.Poly1305.RISCV64.savedOffset
    rw [BitVec.ofNat_add]
    change s.reg 2#5 - 112#64 + (0#64 + BitVec.ofNat 64 (8 * slot.index)) = _
    bv_omega
  rw [addr]
  exact canWrite ⟨slot.index, bounds _ inside⟩

theorem saved_frame (s : CPU) (space : FrameFit (layoutAt s)) :
    Outside (layoutAt s).savedArea s.mem (saved s).mem := by
  have fits : (layoutAt s).bytes - (layoutAt s).saved + (layoutAt s).saved ≤ (layoutAt s).bytes := by
    simp only [layoutAt,Stack.bytes]
    decide
  have v : (layoutAt s).savedArea.Valid := space.extent _ _ fits
  intro p away
  have delta := caller_outside_delta _ v p away
  rw [space.saved_eq] at delta
  rw [(save_effect s).memory]
  exact writeWords_outside _ _ _ 13 p (Nat.le_trans (by decide : 13*8 ≤ 112) delta)



theorem Initial.outside (h : w.Initial b s) : Outside w.frame.area (view s) (savedMemory s) :=
  (saved_frame _ h.layout.good).widen h.saveArea

theorem Initial.saveWrite (h : w.Initial b s) (j : Fin 13) :
    (Access.write (s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8*j.val)) .double).permitted s.mem = true := by
  have w := caller_region_write _ _ (save_valid h.layout.good)
    (fun p hp => h.ready.write p (.inr (h.saveArea p hp))) (8*j.val) 8 (by change 8*j.val+8 ≤ 112;omega)
  rw [h.layout.good.saved_eq] at w
  simp only [Access.permitted,Crypto.RISCV64.Width.bytes,Bool.and_eq_true,beq_iff_eq]
  refine ⟨?_,w⟩
  have eq := h.layout.stack
  change (s.reg 2#5 - 112#64).toNat % 16 = 0 at eq
  simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] at eq ⊢
  omega

theorem Initial.captureRights (h : w.Initial b s) : DataGrants capture s := by
  rw [capture_bytes,dataGrants_append]
  exact ⟨save_grants _ h.saveWrite,
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

def captured (s : CPU) := execute capture s
def entryEvents (s : CPU) := observations capture s

theorem Initial.reserve (h : w.Initial b s) :
    w.Parent b s (entryEvents s) (captured s) ∧
    Initialized s (captured s) ∧ w.Ready b (captured s) ∧
    Outside w.frame.area (view s) (view (captured s)) := by
  have init := initial_effect s
  have checked := fragments.setupOK
  rw [setup_split] at checked
  have path := h.ready.path checked (by simp [h.site,word]) h.captureRights
  refine ⟨path,init,h.ready.keep path,?_⟩
  have equal : view (captured s) = savedMemory s := by
    unfold view captured
    rw [init.memory];rfl
  rw [equal]
  exact h.outside

theorem Initial.held (h : w.Initial b s) (init : Initialized s t) : Held w.req w.frame t := by
  rw [h.frame,h.request]
  exact ⟨init.stack,trivial,init.settings,init.coeff,init.work,init.result,init.proofs⟩

#print axioms Initial.reserve

end Session

end Crypto.Kzg.Fk20.RISCV64
