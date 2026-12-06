import Proofs.Ed25519PublicKey.X86FragmentFromText
import Proofs.Ed25519PublicKey.X86PublicKeySave
import Proofs.Ed25519PublicKey.X86LinkedReplay

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (DataByte)
open Crypto.Poly1305.X86_64 (CodeAuthority callerEnter)
open Crypto.HMACSHA256.X86_64 (saveSlots saveRegister run_save_registers)
open Crypto.SHA512Block.X86_64 (seedDecode SeedCallPlacement)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsFpNeg.X86_64 (localAccesses)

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

structure PublicKeyEntryMemory (base : Val) (auth : Authority) (s : Cpu) : Prop where
  start : s.rip = base
  live : s.ms = none
  text : loaded publicKeyImage base s
  code : CodeAuthority publicKeyImage base auth
  stack : ∀ j < 256,
    canonical ((s.regs.get .rsp - 256#64) + BitVec.ofNat 64 j) = true ∧
      auth.writable ((s.regs.get .rsp - 256#64) + BitVec.ofNat 64 j)
  expandCanonical : canonical (base + 1040#64) = true

private theorem saves_in_frame (s : Cpu) (i : Nat) (bound : i < 6) (j : Nat) (small : j < 8) :
    s.regs.get .rsp - BitVec.ofNat 64 (8 * (i + 1)) + BitVec.ofNat 64 j =
      (s.regs.get .rsp - 256#64) + BitVec.ofNat 64 (256 - 8 * (i + 1) + j) := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  have delta : BitVec.ofNat 64 256 - BitVec.ofNat 64 (8 * (i + 1)) =
      BitVec.ofNat 64 (256 - 8 * (i + 1)) := BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)
  rw [← delta, BitVec.sub_eq_add_neg (s.regs.get .rsp), BitVec.sub_eq_add_neg _ (BitVec.ofNat 64 (8 * (i + 1))),
    ← BitVec.add_assoc, BitVec.sub_add_cancel]

set_option maxRecDepth 8192 in
theorem publicKeySave_fromEntry {base auth s} (call : PublicKeyEntryMemory base auth s) :
    PublicAccess base auth s publicKeySave := by
  have grants := callerEnter_granted 200#64 7 call.live (fun i h p ⟨j, hJ, eq⟩ => by
    subst p
    change j < 8 at hJ
    rw [saves_in_frame s i h j hJ]
    exact call.stack _ (by omega))
  exact fragmentPlacement_fromText (show checkedFragment seedDecode publicKeyImage 0 publicKeySave = true by decide +kernel)
    (by simpa using call.start) call.text call.code grants (publicKeySaved_effect s call.live).1

private theorem expandArgs_granted (auth : Authority) (s : Cpu) :
    observedDataGrants auth publicKeyExpandArgs s := by
  refine ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

set_option maxRecDepth 8192 in
theorem publicKeyExpandArgs_fromEntry {base auth s} (call : PublicKeyEntryMemory base auth s) :
    PublicAccess base auth (publicSaved s) publicKeyExpandArgs := by
  have saved := publicKeySave_fromEntry call
  have text := fragment_keepsText saved call.code call.text
  have cursor := publicKey_entryCursor base s call.start call.live call.expandCanonical
  exact fragmentPlacement_fromText
    (show checkedFragment seedDecode publicKeyImage 17 publicKeyExpandArgs = true by decide +kernel)
    cursor.1 text call.code (expandArgs_granted auth (publicSaved s)) cursor.2.2.2.1

private theorem expandReadyStack (s : Cpu) (live : (publicSaved s).ms = none) :
    (publicExpandReady s).regs.get .rsp = (publicSaved s).regs.get .rsp := by
  have kept (u : Cpu) (live : u.ms = none) : (run publicKeyExpandArgs u).regs.get .rsp = u.regs.get .rsp := by
    simp (config := {decide := true}) [run, publicKeyExpandArgs, Crypto.Poly1305.X86_64.step_mov,
      step_lea, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg,
      Cpu.setReg, Cpu.setRip, Value.writeView_q, Value.trunc_q, Ea.offset, Regs.get_set_ne]
  exact kept _ live

set_option maxRecDepth 8192 in
theorem publicKeyExpandCall_fromEntry {base auth s} (call : PublicKeyEntryMemory base auth s) :
    SeedCallPlacement publicKeyImage base auth (publicExpandReady s) 27 publicExpandDisplacement := by
  have args := publicKeyExpandArgs_fromEntry call
  have afterSave := fragment_keepsText (publicKeySave_fromEntry call) call.code call.text
  have text : loaded publicKeyImage base (publicExpandReady s) := fragment_keepsText args call.code afterSave
  have cursor := publicKey_entryCursor base s call.start call.live call.expandCanonical
  have stack : (publicExpandReady s).regs.get .rsp - 8#64 = s.regs.get .rsp - 256#64 := by
    rw [expandReadyStack s cursor.2.1, (publicKeySaved_effect s call.live).2.2.1,
      Regs.get_set_same, BitVec.sub_sub]
    rfl
  refine ⟨cursor.2.2.1, text, cursor.2.2.2.1, ⟨?_, ?_⟩, ?_⟩
  · rintro p ⟨j, hJ, eq⟩
    change j < 5 at hJ
    subst p
    change canonical ((publicExpandReady s).rip + BitVec.ofNat 64 j) = true ∧ auth.executable _
    rw [cursor.2.2.1, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact call.code.code _ (by
      have extent : 32 ≤ Crypto.Keccak256.byteLength publicKeyImage := by decide +kernel
      omega)
  · intro a aa p hp
    unfold Crypto.SHA512Block.X86_64.seedCallAccess at aa
    rw [List.mem_singleton] at aa
    subst a
    obtain ⟨j, hJ, eq⟩ := hp
    change j < 8 at hJ
    subst p
    change canonical ((publicExpandReady s).regs.get .rsp - 8#64 + BitVec.ofNat 64 j) = true ∧ auth.writable _
    rw [stack]
    exact call.stack _ (by omega)
  · rw [cursor.2.2.1]
    simp only [BitVec.add_assoc]
    exact call.expandCanonical

structure PublicExpandEntryView (base : Val) (s : Cpu) : Prop where
  pc : (publicExpandEntry s).rip = base + 1040#64
  live : (publicExpandEntry s).ms = none
  stack : (publicExpandEntry s).regs.get .rsp = s.regs.get .rsp - 256#64
  scalar : (publicExpandEntry s).regs.get .rdi = s.regs.get .rsp - 248#64
  seed : (publicExpandEntry s).regs.get .rsi = s.regs.get .rdi
  output : (publicExpandEntry s).regs.get .rbx = s.regs.get .rsi

set_option maxRecDepth 8192 in
theorem publicKeyExpandEntry_fromMemory {base auth s} (entry : PublicKeyEntryMemory base auth s) :
    PublicExpandEntryView base s := by
  have cursor := publicKey_entryCursor base s entry.start entry.live entry.expandCanonical
  have call := publicKeyExpandCall_fromEntry entry
  have effect := call_operands (publicExpandReady s) publicExpandDisplacement call.live call.canonical
  have args := parentExpandArgs (publicSaved s) cursor.2.1
  have saved := (publicKeySaved_effect s entry.live).2.2.1
  have stack : (publicSaved s).regs.get .rsp = s.regs.get .rsp - 248#64 := by rw [saved, Regs.get_set_same]
  refine ⟨cursor.2.2.2.2.1, cursor.2.2.2.2.2, ?_, effect.1.trans (args.1.trans stack), ?_, ?_⟩
  · have result := effect.2.2.2.2.1
    change (publicExpandEntry s).regs.get .rsp = (publicExpandReady s).regs.get .rsp - 8#64 at result
    rw [result, expandReadyStack s cursor.2.1, stack, BitVec.sub_sub]
    rfl
  · exact effect.2.1.trans (args.2.1.trans (by rw [saved]; exact Regs.get_set_ne _ _ _ _ (by decide)))
  · exact effect.2.2.2.1.trans (args.2.2.1.trans (by rw [saved]; exact Regs.get_set_ne _ _ _ _ (by decide)))

set_option maxRecDepth 8192 in
theorem publicKeyLinkedEntry_fromMemory {windows base auth s} (entry : PublicKeyEntryMemory base auth s) :
    LinkedPath windows base auth s (publicExpandEntry s) := by
  let addr := imageBase windows base .publicKey
  have address : addr = base := by cases windows <;> simp [addr, imageBase, x86Profile, routineExtent]
  have fetch (u : Cpu) : Crypto.X86_64.FieldReplay.fetch seedDecode publicKeyImage base u =
      routineFetch windows base .publicKey u := by
    change Crypto.X86_64.FieldReplay.fetch seedDecode publicKeyImage base u =
      Crypto.X86_64.FieldReplay.fetch seedDecode publicKeyImage addr u
    rw [address]
  have frame := Crypto.SHA512Block.X86_64.SeedPath.fragment (publicKeySave_fromEntry entry)
  have args := Crypto.SHA512Block.X86_64.SeedPath.fragment (publicKeyExpandArgs_fromEntry entry)
  have invoke := Crypto.SHA512Block.X86_64.seedCall_replays publicKeyImage base auth _ _ _ (by decide)
    publicKey_decodes.2.2.1 (publicKeyExpandCall_fromEntry entry)
  exact (LinkedPath.fromScalar (routine := .publicKey) fetch frame).trans
    ((LinkedPath.fromScalar (routine := .publicKey) fetch args).trans
      (LinkedPath.fromCall (routine := .publicKey) fetch invoke))

end Crypto.Ed25519.PublicKey.X86_64
