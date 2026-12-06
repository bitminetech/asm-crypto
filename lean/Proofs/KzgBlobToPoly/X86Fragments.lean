import Proofs.KzgBlobToPoly.X86Linked

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (DataByte Event)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.BlsFpNeg.X86_64 (LocalForm)

theorem wrapper_form {i : Instr} (checked : (Crypto.Poly1305.X86_64.scalarShape i.op).isSome = true) : LocalForm i := by
  obtain ⟨⟨form, eq⟩, _⟩ := Option.isSome_iff_exists.mp checked
  exact .scalar ⟨form, eq⟩
open Crypto.X86_64.FieldReplay (loaded decodeAt fetch_loaded)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Keccak256 (byteLength)

theorem wrapper_step {base : Val} {authority : Authority} {s : Cpu} {off : Nat} {i : Instr}
    {accesses : List DataAccess}
    (image : loaded x86Instructions base s) (rights : CodeAuthority x86Instructions base authority)
    (pc : s.rip = base + BitVec.ofNat 64 off) (live : s.ms = none)
    (parsed : decodeAt decodeChunk x86Instructions off = some i)
    (span : off + i.len ≤ byteLength x86Instructions)
    (form : Form .wrapper i)
    (seen : Image.observes .wrapper s i = some accesses)
    (data : ∀ a ∈ accesses, ∀ p, DataByte a p →
      canonical p = true ∧ (if a.write then authority.writable p else authority.readable p)) :
    LinkedReplay (family base) authority s [(s.rip, i, accesses)] (step i s) := by
  have fetchOK : ∀ p, DataByte ⟨false, s.rip, i.len⟩ p →
      canonical p = true ∧ authority.executable p := by
    rintro p ⟨j, hj, rfl⟩
    change j < i.len at hj
    rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact rights.code _ (by omega)
  have offBound : off < 2 ^ 64 := by
    have size : byteLength x86Instructions < 2 ^ 64 := by decide +kernel
    omega
  exact .step (r := Image.wrapper) live (fetch_loaded image pc offBound parsed) form seen ⟨fetchOK, data⟩ (.nil _)

theorem scale_step {base : Val} {authority : Authority} {s : Cpu}
    (image : loaded x86Instructions base s) (code : CodeAuthority x86Instructions base authority)
    (pc : s.rip = base + BitVec.ofNat 64 0x22) (live : s.ms = none) :
    LinkedReplay (family base) authority s [(s.rip, scaleIndex, [])] (step scaleIndex s) :=
  wrapper_step image code pc live (by decide +kernel) (by decide +kernel) .scale (by simp [Image.observes])
    (fun _ h => False.elim (List.not_mem_nil h))

open Crypto.BlsFpNeg.X86_64 (localAccesses)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_live_before scalarShape)

def checkWrapper : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: rest =>
    decide (decodeAt decodeChunk x86Instructions off = some i ∧ off + i.len ≤ byteLength x86Instructions) &&
    (scalarShape i.op).isSome && decide (i ≠ scaleIndex) && (rest.isEmpty || Crypto.X86_64.linear i) &&
    checkWrapper (off + i.len) rest

def WrapperGrants (authority : Authority) : List Instr → Cpu → Prop
  | [], _ => True
  | i :: rest, s =>
    (∃ data, localAccesses s i = some data ∧
      ∀ a ∈ data, ∀ p, DataByte a p → canonical p = true ∧
        (if a.write then authority.writable p else authority.readable p)) ∧ WrapperGrants authority rest (step i s)

def wrapperEvents : List Instr → Cpu → List Event
  | [], _ => []
  | i :: rest, s => (s.rip, i, (localAccesses s i).getD []) :: wrapperEvents rest (step i s)

theorem wrapperEvents_length (ops : List Instr) (s : Cpu) :
    (wrapperEvents ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [wrapperEvents, List.length_cons, ih]

theorem wrapperEvents_append (front tail : List Instr) (s : Cpu) :
    wrapperEvents (front ++ tail) s = wrapperEvents front s ++ wrapperEvents tail (execute front s) := by
  induction front generalizing s with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.cons_append, wrapperEvents, ih, execute, List.foldl_cons]

theorem wrapper_fragment {base : Val} {authority : Authority} {s : Cpu} {off : Nat}
    {ops : List Instr} (checked : checkWrapper off ops = true)
    (image : loaded x86Instructions base s) (rights : CodeAuthority x86Instructions base authority)
    (pc : s.rip = base + BitVec.ofNat 64 off) (live : (execute ops s).ms = none)
    (permitted : WrapperGrants authority ops s) :
    LinkedReplay (family base) authority s (wrapperEvents ops s) (execute ops s) := by
  induction ops generalizing off s with
  | nil => exact .nil s
  | cons i rest ih =>
    simp only [checkWrapper, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨⟨⟨parsed, span⟩, shape⟩, notScale⟩, linear⟩, checkedRest⟩ := checked
    obtain ⟨⟨data, observed, allowed⟩, grants⟩ := permitted
    have form := wrapper_form shape
    have started := execute_live_before (i :: rest) s live
    have seen : Image.observes .wrapper s i = some data := by simpa [Image.observes, notScale] using observed
    have head := wrapper_step image rights pc started parsed span (.wrapper form) seen allowed
    cases rest with
    | nil => simpa only [wrapperEvents, observed, Option.getD_some] using head
    | cons nxt tail =>
      have nextLive := execute_live_before (nxt :: tail) (step i s) live
      have nextPC := form.next_pc started nextLive (by simpa using linear)
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at nextPC
      have finished := ih checkedRest (head.keeps_code rights image) nextPC live grants
      simpa only [wrapperEvents, observed, Option.getD_some, List.singleton_append] using head.append finished

end Crypto.Kzg.BlobToPoly.X86_64
