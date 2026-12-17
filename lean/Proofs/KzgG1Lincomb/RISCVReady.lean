import Proofs.KzgG1Lincomb.RISCVCapture

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.RISCV64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)

open Crypto.RISCV64 (CPU Access)
open Crypto.X25519.Invert.RISCV64 (execute observations)

open Crypto.Kzg.BatchInverse (Outside)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read caller_region_write caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_outside frameMem)
variable {c : Context}

open Crypto.X25519.Invert.RISCV64 (Op DataGrants dataGrants_append)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.Secp256k1.PointMul.RISCV64 (liftPoly)
abbrev Context.Path (c : Context) := Crypto.RISCV64.Linked.Replay (imagesAt c.base)

structure Ready (c : Context) (s : CPU) : Prop where
  layout : Layout c.req c.frame
  code : Crypto.RISCV64.Linked.Loaded (imagesAt c.base) s.mem
  exec : Crypto.Poly1305.RISCV64.CodeGrants Image.riscvInstructions c.base s
  read : ∀ p, available c.req c.frame p → s.mem.canRead p 1 = true
  write : ∀ p, c.req.writable p ∨ c.frame.area.Contains p → s.mem.canWrite p 1 = true

theorem Ready.saveArea {s : CPU} (h : Ready c s) (p : Address) (hp : c.frame.savedArea.Contains p) :
    c.frame.area.Contains p := h.layout.saved p hp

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


theorem Ready.outside (h : Ready c c.entry) : Outside c.frame.area (view c.entry) (savedMemory c.entry) :=
  (saved_frame _ h.layout.good).widen h.saveArea

theorem Ready.saveWrite (h : Ready c c.entry) (j : Fin 13) :
    (Access.write (c.entry.reg 2#5 - 112#64 + BitVec.ofNat 64 (8*j.val)) .double).permitted c.entry.mem = true := by
  have w := caller_region_write _ _ (save_valid h.layout.good)
    (fun p hp => h.write p (.inr (h.saveArea p hp))) (8*j.val) 8 (by change 8*j.val+8 ≤ 112;omega)
  rw [h.layout.good.saved_eq] at w
  simp only [Access.permitted,Crypto.RISCV64.Width.bytes,Bool.and_eq_true,beq_iff_eq]
  refine ⟨?_,w⟩
  have eq := h.layout.stack
  change (c.entry.reg 2#5 - 112#64).toNat % 16 = 0 at eq
  simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] at eq ⊢
  omega

theorem Ready.countRead (h : Ready c c.entry) :
    (Access.read c.req.count .double).permitted (savedMemory c.entry) = true := by
  have a := caller_region_read _ _ h.layout.valid.length (fun p hp => h.read p (.inl (.inl (.inr (.inr hp))))) 0 8 le_rfl
  rw [show BitVec.ofNat 64 0 = 0#64 by rfl,BitVec.add_zero] at a
  simp only [Access.permitted,Crypto.RISCV64.Width.bytes,Bool.and_eq_true,beq_iff_eq]
  refine ⟨h.layout.aligned.2.2.1,?_⟩
  rw [savedMemory,(save_effect _).memory]
  exact writeWords_canRead _ _ _ _ _ _ a

theorem Ready.workRead (h : Ready c c.entry) :
    (Access.read c.req.work .double).permitted (savedMemory c.entry) = true := by
  have a := caller_region_read _ _ h.layout.valid.scratch (fun p hp => h.read p (.inl (.inr (.inl hp)))) 0 8 h.layout.valid.header
  rw [show BitVec.ofNat 64 0 = 0#64 by rfl,BitVec.add_zero] at a
  simp only [Access.permitted,Crypto.RISCV64.Width.bytes,Bool.and_eq_true,beq_iff_eq]
  refine ⟨h.layout.aligned.2.2.2.1,?_⟩
  rw [savedMemory,(save_effect _).memory]
  exact writeWords_canRead _ _ _ _ _ _ a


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
end Crypto.Kzg.G1Lincomb.RISCV64
