import Proofs.BlsFpFromBytes64.RISCVWindows
import Proofs.BlsKeyCacheFill.RISCVValidate
namespace Crypto.BlsKeyCacheFill.RISCV64
open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read restrictMem)
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsFpFromBytes64.RISCV64 (double_read_window double_write_window add_aligned)
open Crypto.ARM64.Imported (canWrite_cells_eq canRead_cells_eq)
open Crypto.X25519.Invert.RISCV64 (DataGrants)
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlots frameSlot_index)
open Crypto.Poly1305.RISCV64 (frameSlotAddress savedOffset)
set_option maxRecDepth 18000
set_option maxHeartbeats 380000

variable {s : Session} {t : Position} {i : Nat}

def slots (c : CPU) : Region := ⟨c.reg 2#5 - 112#64,112⟩

theorem Session.saved_eq (s : Session) : (layoutAt s.cpu).savedArea = slots s.cpu :=
  s.good.saved_eq

theorem Session.saved_valid (s : Session) : (slots s.cpu).Valid := by
  rw [← s.saved_eq]
  exact s.good.extent _ _ (by change 3024-112+112 ≤ 3024;decide)

theorem Session.saved_inside (s : Session) (p : Addr) (hit : (slots s.cpu).Contains p) :
    (layoutAt s.cpu).area.Contains p := by
  rw [← s.saved_eq] at hit
  exact s.good.inside _ _ (by change 3024-112+112 ≤ 3024;decide) p hit

theorem Session.saved_align (s : Session) : (slots s.cpu).base.toNat % 8 = 0 := by
  change (s.cpu.reg 2#5 - 112#64).toNat % 8 = 0
  have := s.res.room
  have := s.res.stackAlign
  rw [BlsFpFromBytes.StandardRISCV64.stack_sub _ (by omega)]
  omega

theorem Session.low (s : Session) : (layoutAt s.origin).low.toNat % 8 = 0 := by
  change (s.cpu.reg 2#5 - 256#64).toNat % 8 = 0
  have room := s.res.room
  have align := s.res.stackAlign
  rw [BlsFpFromBytes.StandardRISCV64.stack_sub _ (by omega)]
  omega

theorem local_owned (s : Session) (t : Position) (p : Addr) (hit : (sc s.cpu).exclusive p) :
    (localCPU s t).mem.cells p = t.cpu.mem.cells p := restricted_owned _ _ _ hit

theorem local_read (s : Session) (t : Position) (x : Addr) (held : (sc s.cpu).protected x) :
    (localCPU s t).mem.canRead x 1 = t.cpu.mem.canRead x 1 := by
  apply restricted_read
  intro i hi
  have : i = 0 := by omega
  simpa [this] using held

theorem local_write (s : Session) (t : Position) (x : Addr) (held : (sc s.cpu).exclusive x) :
    (localCPU s t).mem.canWrite x 1 = t.cpu.mem.canWrite x 1 := by
  apply canWrite_cells_eq
  intro i hi
  have : i = 0 := by omega
  apply local_owned
  simpa [this] using held

theorem Running.word (a : Running s t) {r : Region} (v : r.Valid) (align : r.base.toNat % 8 = 0)
    (grants : ∀ p, r.Contains p → (sc s.cpu).protected p ∧ s.cpu.mem.canRead p 1 = true)
    (off : Nat) (al : off % 8 = 0) (fit : off+8 ≤ r.bytes) :
    canRead (localCPU s t) (r.base+BitVec.ofNat 64 off) :=
  double_read_window v align (fun p h => (local_read s t p (grants p h).1).trans
    ((a.grants p (grants p h).1).2 (grants p h).2)) off al fit

theorem Running.write (a : Running s t) {r : Region} (v : r.Valid) (align : r.base.toNat % 8 = 0)
    (grants : ∀ p, r.Contains p → (sc s.cpu).exclusive p ∧ s.cpu.mem.canWrite p 1 = true)
    (off : Nat) (al : off % 8 = 0) (fit : off+8 ≤ r.bytes) :
    (Access.write (r.base+BitVec.ofNat 64 off) .double).permitted (localCPU s t).mem = true :=
  double_write_window v align (fun p h => (local_write s t p (grants p h).1).trans
    ((a.grants p (.inr (grants p h).1)).1.trans (grants p h).2)) off al fit

theorem Running.lookup (a : Running s t) (hi : (request s.origin).active i) :
    ReadAt (localCPU s t) (request s.origin) i := by
  rw [s.request_eq] at hi ⊢
  have v := s.res.valid
  have hdr := a.word v.header_valid v.cacheAligned (fun p h =>
    ⟨.inl (.inr (.inr (.inr (.inr (.inl (.inr (.inr h))))))),s.res.readInput p (.inl (.inr (.inr h)))⟩)
  have entry := a.word (v.slot_valid hi) (v.slot_aligned i) (fun p h =>
    ⟨.inr (.inr ⟨i,hi,h⟩),s.res.readEntry p ⟨i,hi,h⟩⟩)
  have input := a.word (v.input_valid hi) (v.input_aligned i) (fun p h =>
    ⟨.inl (.inr (.inr (.inr (.inr (.inr ⟨i,hi,h⟩))))),s.res.readInput p (.inr ⟨i,hi,h⟩)⟩)
  refine ⟨hdr 8 rfl (by change _ ≤ 32;decide),hdr 16 rfl (by change _ ≤ 32;decide),?_,?_,?_⟩
  · have h := entry 0 rfl (by change _ ≤ 152;decide)
    simpa using h
  · intro j hj
    rw [BitVec.add_assoc,←show BitVec.ofNat 64 8 = 8#64 from rfl,←BitVec.ofNat_add]
    exact entry _ (by omega) (by change _ ≤ 152;omega)
  · exact fun j hj => input (8*j) (by simp) (by change _ ≤ 48;omega)

theorem Running.store (a : Running s t) (hi : (request s.origin).active i)
    (h : InSlot (request s.origin) i (localCPU s t)) (sp : (localCPU s t).reg 2#5 = (layoutAt s.origin).low) :
    StoreAccess (localCPU s t) := by
  have key := (a.lookup hi).input
  have tmp := a.word (point_valid s.good) s.low (fun p w =>
    ⟨.inr (.inl (s.good.acc_inside p w)),s.res.readStack p (s.good.acc_inside p w)⟩)
  have entry := a.write (s.valid.slot_valid hi) (s.valid.slot_aligned i) (fun p w => by
    rw [s.request_eq] at hi w
    exact ⟨.inr ⟨i,hi,w⟩,s.res.writeOutput p ⟨i,hi,w⟩⟩)
  constructor
  · rw [h.key];exact key
  · rw [h.entry]
    intro j hj
    rw [BitVec.add_assoc,←show BitVec.ofNat 64 8 = 8#64 from rfl,←BitVec.ofNat_add]
    exact entry _ (by omega) (by change _ ≤ 152;omega)
  · rw [sp];exact fun j hj => tmp (8*j) (by simp) (by change _ ≤ 144;omega)
  · rw [h.entry]
    intro j hj
    rw [BitVec.add_assoc,←show BitVec.ofNat 64 56 = 56#64 from rfl,←BitVec.ofNat_add]
    exact entry _ (by omega) (by change _ ≤ 152;omega)
  · rw [tagWrite,h.entry]
    simpa using entry 0 rfl (by change _ ≤ 152;decide)

theorem Session.saved_input (s : Session) {r : Region} (v : r.Valid) (align : r.base.toNat % 8 = 0)
    (input : ∀ p, r.Contains p → (request s.cpu).readable p)
    (i : Nat) (al : i % 8 = 0) (fit : i+8 ≤ r.bytes) :
    canRead (Crypto.BlsKeyCacheFill.RISCV64.saved s.origin) (r.base+BitVec.ofNat 64 i) := by
  refine double_read_window v align ?_ i al fit
  intro p h
  have hp := input p h
  have held : (sc s.cpu).shared p := .inr (.inr (.inr (.inr hp)))
  refine Eq.trans ?_ ((local_read s s.first p (.inl held)).trans (s.res.readInput p hp))
  apply canRead_cells_eq
  intro j hj
  have : j = 0 := by omega
  simp [this]
  exact saved_outside s.origin s.good p (s.res.apart.2 p hp)

theorem Session.capture (s : Session) : DataGrants capture s.origin := by
  have v := s.res.valid
  apply capture_grants
  · intro j
    exact s.begin.write s.saved_valid s.saved_align (fun p h =>
      ⟨.inl (s.saved_inside p h),s.res.writeStack p (s.saved_inside p h)⟩) (8*j.val) (by simp)
      (by change _ ≤ 112;omega)
  · have h := s.saved_input v.firstValid v.firstAligned (fun _ h => .inl (.inl h)) 0 rfl le_rfl
    simp only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at h
    exact h
  · have h := s.saved_input v.countValid v.countAligned (fun _ h => .inl (.inr (.inl h))) 0 rfl le_rfl
    simp only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at h
    exact h
  · exact s.saved_input v.header_valid v.cacheAligned (fun _ h => .inl (.inr (.inr h))) 24 rfl le_rfl

theorem Running.restore (a : Running s t) {x : CPU} (stack : x.reg 2#5 = (layoutAt s.origin).low)
    (mem : x.mem = (localCPU s t).mem) :
    ∀ slot ∈ frameSlots, (Access.read (frameSlotAddress 144 x slot) .double).permitted x.mem = true := by
  intro slot h
  rw [show frameSlots = (List.range 13).map frameSlot by decide +kernel] at h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  let j : Fin 13 := ⟨i,List.mem_range.mp hi⟩
  change (Access.read (frameSlotAddress 144 x (frameSlot j.val)) .double).permitted _ = true
  rw [frameSlotAddress,savedOffset,frameSlot_index j]
  have address : x.reg 2#5 + BitVec.ofNat 64 (144 + 8 * j.val) =
      (s.cpu.reg 2#5 - 112#64) + BitVec.ofNat 64 (8 * j.val) := by
    rw [stack,BitVec.ofNat_add]
    change s.cpu.reg 2#5 - 256#64 + _ = _
    bv_omega
  rw [address,mem]
  exact a.word s.saved_valid s.saved_align (fun p h =>
    ⟨.inr (.inl (s.saved_inside p h)),s.res.readStack p (s.saved_inside p h)⟩) (8*j.val) (by simp)
    (by change 8*j.val+8 ≤ 112;omega)

end Crypto.BlsKeyCacheFill.RISCV64
