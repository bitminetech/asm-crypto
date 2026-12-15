import Proofs.BlsKeyCacheFill.X86Validate
namespace Crypto.BlsKeyCacheFill.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace entrySaved)
open Crypto.BlsG1Add.Standard.X86_64 (ReadWord)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxRecDepth 18000
set_option maxHeartbeats 3600000

variable {adx : Bool} {base : Val}

theorem Session.saved_eq (s : Session adx base) : (layoutAt s.cpu).savedArea = entrySaved s.cpu := by
  rw [(stack_good s.cpu s.res.room).saved_eq];rfl

theorem Session.saved_valid (s : Session adx base) : (entrySaved s.cpu).Valid := by
  rw [← s.saved_eq]
  exact (stack_good s.cpu s.res.room).extent _ _ (by change 2712-48+48 ≤ 2712;decide)

theorem Session.saved_inside (s : Session adx base) (p : Val) (h : (entrySaved s.cpu).Contains p) :
    (workStack s.cpu).Contains p := by
  rw [← s.saved_eq] at h
  exact (stack_good s.cpu s.res.room).inside _ _ (by change 2712-48+48 ≤ 2712;decide) p h

theorem Session.return_reads (s : Session adx base) {t : Cpu}
    (stack : t.regs.get .rsp = s.cpu.regs.get .rsp - 200#64) :
    ∀ i < 56, canonical (t.regs.get .rsp+152#64+BitVec.ofNat 64 i) = true ∧
      s.rights.readable (t.regs.get .rsp+152#64+BitVec.ofNat 64 i) := by
  intro i hi
  have anchor : t.regs.get .rsp+152#64 = (entrySaved s.cpu).base := by
    change _ = s.cpu.regs.get .rsp-48#64
    rw [stack];bv_omega
  rw [anchor]
  by_cases short : i < 48
  · exact s.read _ (.inl (s.saved_inside _ (caller_region_contains_offset _ s.saved_valid i short)))
  · have pos : (entrySaved s.cpu).base + BitVec.ofNat 64 i =
        s.cpu.regs.get .rsp + BitVec.ofNat 64 (i-48) := by
      have eq : BitVec.ofNat 64 i = 48#64 + BitVec.ofNat 64 (i-48) := by
        rw [← show BitVec.ofNat 64 48 = 48#64 from rfl,← BitVec.ofNat_add,Nat.add_sub_of_le (by omega)]
      change s.cpu.regs.get .rsp-48#64 + _ = _
      rw [eq,← BitVec.add_assoc,BitVec.sub_add_cancel]
    rw [pos]
    exact s.read _ (.inr (.inl (.inl (caller_region_contains_offset _ s.res.linkValid (i-48)
      (by change i-48 < 8;omega)))))

open Crypto.BlsG1Add.Standard.X86_64 (WriteWord)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.BlsG1Uncompress.X86_64 (callerLink)
open Crypto.BlsKeyValidatePoint.X86_64 (byteView_cells)
open Crypto.BlsG1InSubgroup.X86_64 (read_word_of_frame)

theorem Session.addr (s : Session adx base) (i : Nat) (h : i < Crypto.Keccak256.byteLength instructions) :
    canonical (base + BitVec.ofNat 64 i) = true :=
  s.res.canonical _ (.inl (.inl (.inl (caller_region_contains_offset _ s.res.imageValid i h))))

theorem Session.word (s : Session adx base) {r : Region} (v : r.Valid)
    (read : ∀ p, r.Contains p → readAt adx base s.cpu p)
    (i : Nat) (fit : i+8 ≤ r.bytes) : ReadWord s.rights (r.base + BitVec.ofNat 64 i) := by
  intro j hj
  rw [BitVec.add_assoc,←BitVec.ofNat_add]
  exact s.read _ (read _ (caller_region_contains_offset _ v _ (by omega)))

theorem Session.input (s : Session adx base) {r : Region} (v : r.Valid)
    (read : ∀ p, r.Contains p → (request s.cpu).readable p) (i : Nat) (fit : i+8 ≤ r.bytes) :
    ReadWord s.rights (r.base + BitVec.ofNat 64 i) :=
  s.word v (fun p h => .inr (.inr (.inl (read p h)))) i fit

theorem Session.entry (s : Session adx base) : DataGrants s.rights capture s.cpu := by
  apply capture_grants _ _ s.res.live s.saved_valid (fun p h => s.write p (.inl (s.saved_inside p h)))
  · have a := s.input s.res.valid.firstValid (fun _ h => .inl (.inl h)) 0 le_rfl
    simp only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at a
    exact a
  · exact s.input s.res.valid.header_valid (fun _ h => .inl (.inr (.inr h))) 24 le_rfl
  · have a := s.input s.res.valid.countValid (fun _ h => .inl (.inr (.inl h))) 0 le_rfl
    simp only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at a
    exact a

variable {i : Nat}

theorem Session.lookup (s : Session adx base) (hi : (request s.cpu).active i) :
    ReadAt s.rights (request s.cpu) i := by
  have hdr := s.input s.res.valid.header_valid (fun _ h => .inl (.inr (.inr h)))
  have slots := s.word (s.res.valid.slot_valid hi) (fun _ h => .inr (.inl (.inr ⟨i,hi,h⟩)))
  refine ⟨hdr 8 (by change _ ≤ 32;decide),hdr 16 (by change _ ≤ 32;decide),?_,?_,?_⟩
  · have a := slots 0 (by change _ ≤ 152;decide)
    simp only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at a
    exact a
  · intro j
    rw [←show BitVec.ofNat 64 8 = 8#64 from rfl,←BitVec.ofNat_add]
    exact slots _ (by change _ ≤ 152;omega)
  · intro j
    exact s.input (s.res.valid.input_valid hi) (fun _ h => .inr ⟨i,hi,h⟩) _ (by change _ ≤ 48;omega)

theorem Session.store (s : Session adx base) {t : Cpu} (hi : (request s.cpu).active i)
    (slot : InSlot (request s.cpu) i t) (stack : t.regs.get .rsp = (layoutAt s.cpu).low) :
    StoreAccess s.rights t := by
  have room := s.space hi
  have put (off : Nat) (fit : off+8 ≤ 152) : WriteWord s.rights
      (((request s.cpu).slot i).base + BitVec.ofNat 64 off) := by
    intro j hj
    rw [BitVec.add_assoc,←BitVec.ofNat_add]
    exact s.write _ (.inr ⟨i,hi,caller_region_contains_offset _ (room.valid.slot_valid hi) _
      (by change off+j < 152;omega)⟩)
  constructor
  · rw [slot.entry,slot.key]
    refine ⟨fun j hj => (s.lookup hi).input ⟨j,hj⟩,?_⟩
    intro j hj
    rw [BitVec.add_assoc,←show BitVec.ofNat 64 8 = 8#64 from rfl,←BitVec.ofNat_add]
    exact put _ (by omega)
  · rw [slot.entry,stack]
    constructor
    · intro j hj
      exact s.word (point_valid room.good) (fun p h => .inl (room.good.acc_inside p h))
        (8*j) (by change _ ≤ 144;omega)
    · intro j hj
      rw [BitVec.add_assoc,←show BitVec.ofNat 64 56 = 56#64 from rfl,←BitVec.ofNat_add]
      exact put _ (by omega)
  · rw [slot.entry]
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using put 0 (by decide)

theorem Session.link (s : Session adx base) {t : Cpu} {e} (path : s.path s.cpu e t) :
    t.mem.readSize .q (s.cpu.regs.get .rsp) = s.cpu.mem.readSize .q (s.cpu.regs.get .rsp) := by
  have stable p (hit : (callerLink s.cpu).Contains p) :=
    byteView_cells (Session.frozen (s := s) path p (.inr (.inr (.inr hit))))
  have link := read_word_of_frame s.res.linkValid stable 0 (by change 0 + 8 ≤ 8;decide)
  simp only [callerLink,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at link
  exact link

end Crypto.BlsKeyCacheFill.X86_64
