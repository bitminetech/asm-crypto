import Proofs.Ed25519PublicKey.X86FragmentFromText

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.Poly1305.X86_64 (CodeAuthority callerStack caller_enter_execution entered_caller_state)
open Crypto.X86_64.FieldReplay (loaded decodeAt)
open Crypto.Keccak256 (DecodedBytes decodedBytes instructionAt)

private abbrev NativeAccess := MachineSeedAccess decodeChunk blockImage

private theorem compressorParcel {off : Nat} {i : Instr} (found : decodeAt decodeChunk blockImage off = some i) :
    Nonempty (DecodedBytes decodeChunk Instr.len blockImage 0 off i) := by
  unfold decodeAt instructionAt at found
  obtain ⟨sites, scanned, lookup⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨entry, picked, result⟩ := Option.bind_eq_some_iff.mp lookup
  have site : entry = (off, i) := Prod.ext (by simpa using List.find?_some picked) (Option.some.inj result)
  have present := List.mem_of_find?_eq_some picked
  rw [site] at present
  exact decodedBytes scanned present

theorem compressorFragment {base auth s code} (access : NativeAccess base auth s code) :
    FragmentPlacement base auth s code := by
  induction access with
  | nil => exact .nil _
  | next one rest ih =>
    obtain ⟨parcel⟩ := compressorParcel one.instruction
    have inside : parcel.bytes ∈ blockImage :=
      Eq.mpr (congrArg (List.Mem parcel.bytes) parcel.partition)
        (List.mem_append_right _ List.mem_cons_self)
    exact .next ⟨one.off, one.fits, one.site, one.instruction, one.live, one.code, parcel.bytes,
      inside, parcel.decoded, one.data, one.reads, one.grants⟩ ih

open Crypto.HMACSHA256.X86_64 (popInstruction restoreSlot pop_step)

theorem popAccesses {s : Cpu} {auth : Authority} (slots : List (GPR × Nat))
    (live : s.ms = none) (safe : ∀ slot ∈ slots, slot.1 ≠ .rsp)
    (grant : ∀ j < 8 * (slots.length + 1), canonical (s.regs.get .rsp + BitVec.ofNat 64 j) = true ∧
      auth.readable (s.regs.get .rsp + BitVec.ofNat 64 j)) :
    observedDataGrants auth (slots.map popInstruction ++ [⟨.ret, 1⟩]) s := by
  induction slots generalizing s with
  | nil =>
    refine ⟨⟨[⟨false, s.regs.get .rsp, 8⟩], rfl, ?_⟩, trivial⟩
    intro a present p ⟨j, fit, pos⟩
    rw [List.mem_singleton] at present
    subst a
    subst p
    exact grant j (by simpa using fit)
  | cons slot rest ih =>
    refine ⟨⟨[⟨false, s.regs.get .rsp, 8⟩], rfl, ?_⟩, ?_⟩
    · intro a present p ⟨j, fit, pos⟩
      rw [List.mem_singleton] at present
      subst a
      subst p
      exact grant j (by
        change j < 8 at fit
        simp only [List.length_cons]
        omega)
    · rw [pop_step _ _ live]
      apply ih (s := restoreSlot s slot) live (fun item present => safe item (List.mem_cons_of_mem _ present))
      intro j fit
      have same : (restoreSlot s slot).regs.get .rsp = s.regs.get .rsp + 8#64 := by
        simp only [restoreSlot, Regs.get_set_ne _ _ _ _ (safe slot (by simp)), Regs.get_set_same]
      rw [same, BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add]
      exact grant (8 + j) (by simp only [List.length_cons]; omega)

open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (DataByte)
open Crypto.Poly1305.X86_64 (callerEnter)
open Crypto.HMACSHA256.X86_64 (saveSlots saveRegister run_save_registers)

theorem observedGrants_append (a b : List Instr) (access : Authority) (s : Cpu) :
    observedDataGrants access (a ++ b) s ↔
      observedDataGrants access a s ∧ observedDataGrants access b (run a s) := by
  induction a generalizing s with
  | nil => simp [observedDataGrants, run]
  | cons i rest ih => simp only [List.cons_append, observedDataGrants, ih, run, List.foldl_cons, and_assoc]

private theorem pushes_granted (slots : List (GPR × Nat)) (access : Authority) (s : Cpu) (live : s.ms = none)
    (permitted : ∀ i < slots.length, ∀ p, DataByte ⟨true, s.regs.get .rsp - BitVec.ofNat 64 (8 * (i + 1)), 8⟩ p →
      canonical p = true ∧ access.writable p) :
    observedDataGrants access (slots.map fun (r, len) => ⟨.push .q (.reg r), len⟩) s := by
  induction slots generalizing s with
  | nil => exact trivial
  | cons slot tail ih =>
    let instr : Instr := ⟨.push .q (.reg slot.1), slot.2⟩
    let event : DataAccess := ⟨true, s.regs.get .rsp - 8#64, 8⟩
    have exactStep : step instr s = saveRegister s slot := run_save_registers [slot] s live
    refine ⟨⟨[event], rfl, ?_⟩, ?_⟩
    · intro a ha p hp
      rw [List.mem_singleton] at ha
      subst a
      exact permitted 0 (by simp) p hp
    · rw [show step instr s = _ from exactStep]
      apply ih (saveRegister s slot) live
      intro i hi p hp
      apply permitted (i + 1) (by simp; omega) p
      have pos : (saveRegister s slot).regs.get .rsp - BitVec.ofNat 64 (8 * (i + 1)) =
          s.regs.get .rsp - BitVec.ofNat 64 (8 * (i + 1 + 1)) := by
        simp only [saveRegister, Regs.get_set_same]
        rw [BitVec.sub_sub, show 8 * (i + 1 + 1) = 8 * (i + 1) + 8 from Nat.mul_add _ _ _,
          BitVec.ofNat_add]
        ac_rfl
      simpa only [pos] using hp

theorem callerEnter_granted {s : Cpu} {auth : Authority} (size : Val) (len : Nat) (live : s.ms = none)
    (slots : ∀ i < 6, ∀ p, DataByte ⟨true, s.regs.get .rsp - BitVec.ofNat 64 (8 * (i + 1)), 8⟩ p →
      canonical p = true ∧ auth.writable p) :
    observedDataGrants auth (callerEnter size len) s := by
  unfold callerEnter
  apply (observedGrants_append _ _ _ _).mpr
  refine ⟨pushes_granted saveSlots auth s live (by exact slots), ?_⟩
  refine ⟨⟨[], rfl, by simp⟩, trivial⟩

end Crypto.Ed25519.PublicKey.X86_64
