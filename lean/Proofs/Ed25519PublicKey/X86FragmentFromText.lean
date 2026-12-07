import Proofs.SHA512Block.X86SeedCopyReplay
import Proofs.BlsFpNeg.X86Forms
import Proofs.SHA512Block.X86BlockPublicReplay

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (DataByte)
open Crypto.BlsFpNeg.X86_64 (LocalForm localAccesses local_memory_effect)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Poly1305.X86_64 (CodeAuthority execute_live_before)
open Crypto.SHA512Block.X86_64 (seedForm MachineSeedAccess)
open Crypto.X86_64.FieldReplay (loaded decodeAt)
open Crypto.Keccak256 (byteLength)

def checkedFragment (decoder : Array UInt8 → Option Instr) (image : List (Array UInt8)) :
    Nat → List Instr → Bool
  | _, [] => true
  | off, instr :: rest =>
    decide (decodeAt decoder image off = some instr ∧ off + instr.len ≤ byteLength image ∧ off < 2 ^ 64) &&
    (seedForm instr.op).isSome && (rest.isEmpty || Crypto.X86_64.linear instr) &&
    checkedFragment decoder image (off + instr.len) rest

def observedDataGrants (access : Authority) : List Instr → Cpu → Prop
  | [], _ => True
  | i :: tail, s =>
    (∃ events, localAccesses s i = some events ∧
      ∀ a ∈ events, ∀ p, DataByte a p → canonical p = true ∧
        (if a.write then access.writable p else access.readable p)) ∧ observedDataGrants access tail (step i s)

theorem fragmentDataGrants_fromObservations {code : List Instr} {auth : Authority} {s : Cpu}
    (forms : ∀ i ∈ code, ∀ u : Cpu, (localAccesses u i).isSome = true)
    (coverage : ∀ e ∈ Crypto.SHA512Block.X86_64.blockObservation code s,
      ∀ a ∈ e.2.2, ∀ p, DataByte a p → canonical p = true ∧
        (if a.write then auth.writable p else auth.readable p)) : observedDataGrants auth code s := by
  induction code generalizing s with
  | nil => trivial
  | cons instr remaining ih =>
    obtain ⟨events, present⟩ := Option.isSome_iff_exists.mp (forms instr List.mem_cons_self s)
    refine ⟨⟨events, present, ?_⟩, ih (fun i h => forms i (List.mem_cons_of_mem _ h)) ?_⟩
    · intro a member p byte
      have here : (s.rip, instr, events) ∈ Crypto.SHA512Block.X86_64.blockObservation (instr :: remaining) s := by
        simp [Crypto.SHA512Block.X86_64.blockObservation, present]
      exact coverage _ here a member p byte
    · intro e later
      exact coverage e (List.mem_cons_of_mem _ later)

private theorem keepsLoaded {image : List (Array UInt8)} {base : Val} {access : Authority}
    {i : Instr} {s : Cpu} {seen : List DataAccess} (entry : CodeAuthority image base access)
    (bytes : loaded image base s) (form : LocalForm i) (live : s.ms = none)
    (observed : localAccesses s i = some seen) (rights : PermittedAccesses access s i seen) :
    loaded image base (step i s) := by
  obtain ⟨effect, touch, memory, _⟩ := local_memory_effect i s s.mem seen form live observed (fun _ _ => rfl)
  intro k inside
  let p := base + BitVec.ofNat 64 k
  have keep : ¬effect.touches p := by
    intro h
    obtain ⟨a, present, writes, location⟩ := touch p h
    have permission := (rights.2 a present p location).2
    exact entry.separate p (entry.code k inside).2 (by simpa [writes] using permission)
  change UInt8.ofBitVec ((step i s).mem.read p) = _
  rw [memory, effect.frame _ _ keep]
  exact bytes k inside

set_option maxRecDepth 8192 in
theorem fragmentPlacement_fromText {decoder : Array UInt8 → Option Instr} {image : List (Array UInt8)}
    {base : Val} {access : Authority} {s : Cpu} {off : Nat} {code : List Instr}
    (checked : checkedFragment decoder image off code = true)
    (pc : s.rip = base + BitVec.ofNat 64 off) (bytes : loaded image base s)
    (text : CodeAuthority image base access) (data : observedDataGrants access code s)
    (live : (run code s).ms = none) :
    MachineSeedAccess decoder image base access s code := by
  induction code generalizing s off with
  | nil => exact .nil _
  | cons i tail ih =>
    simp only [checkedFragment, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨⟨decoded, fits, bound⟩, shape⟩, linear⟩, rest⟩ := checked
    obtain ⟨⟨events, observed, grants⟩, remaining⟩ := data
    have current : s.ms = none := execute_live_before (i :: tail) s live
    have granted : PermittedAccesses access s i events := by
      refine ⟨?_, grants⟩
      rintro _ ⟨j, bound, rfl⟩
      change j < i.len at bound
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact text.code _ (by omega)
    have head := (show Crypto.SHA512Block.X86_64.MachineSeedParcel decoder image base access s i from
      ⟨off, bound, pc, decoded, current, bytes, shape, events, observed, granted⟩)
    cases tail with
    | nil => exact .next head (.nil _)
    | cons j js =>
      obtain ⟨⟨kind, proof⟩, _⟩ := Option.isSome_iff_exists.mp shape
      have form : LocalForm i := .scalar ⟨kind, proof⟩
      have nextLive : (step i s).ms = none := execute_live_before (j :: js) (step i s) live
      have nextPC := form.next_pc current nextLive (by simpa using linear)
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at nextPC
      exact .next head (ih rest nextPC (keepsLoaded text bytes form current observed granted) remaining live)

theorem fragment_keepsOtherText {decoder : Array UInt8 → Option Instr} {image : List (Array UInt8)}
    {base otherBase : Val} {otherCode : List (Array UInt8)} {access : Authority} {s : Cpu} {code : List Instr}
    (path : MachineSeedAccess decoder image base access s code)
    (text : CodeAuthority otherCode otherBase access) (bytes : loaded otherCode otherBase s) :
    loaded otherCode otherBase (run code s) := by
  induction path with
  | nil => exact bytes
  | @next state instr tail first rest ih =>
    obtain ⟨⟨kind, proof⟩, _⟩ := Option.isSome_iff_exists.mp first.allowedForm
    have form : LocalForm instr := .scalar ⟨kind, proof⟩
    exact ih (keepsLoaded text bytes form first.live first.reads first.grants)

theorem fragment_keepsText {decoder : Array UInt8 → Option Instr} {image : List (Array UInt8)}
    {base : Val} {access : Authority} {s : Cpu} {code : List Instr}
    (path : MachineSeedAccess decoder image base access s code)
    (text : CodeAuthority image base access) (bytes : loaded image base s) :
    loaded image base (run code s) :=
  fragment_keepsOtherText path text bytes

end Crypto.Ed25519.PublicKey.X86_64
