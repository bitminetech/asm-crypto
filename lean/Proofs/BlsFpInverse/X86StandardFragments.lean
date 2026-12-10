import Proofs.BlsFpInverse.X86StandardWrapper
import Proofs.BlsFpInverse.X86StandardEntry
import Proofs.Poly1305.X86LeafPath

namespace Crypto.BlsFpInverse.X86_64.Standard

open X86 Crypto.Baseline
open Crypto.HMACSHA256.X86_64 (PermittedAccesses returnCode)
open Crypto.Poly1305.X86_64 (CodeAuthority operationChecked operation_checked execute_live_before)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (DataByte)
open Crypto.X86_64.FieldReplay (decodeAt fetch_loaded loaded)
open Crypto.Keccak256 (byteLength)

def admitted (i : Instr) : Bool := (decide (i = nop)) || operationChecked i.op

private theorem fragment_form {i : Instr} (checked : admitted i = true) : WrapperForm i := by
  rcases Bool.or_eq_true_iff.mp checked with idle | ordinary
  · exact .idle (of_decide_eq_true idle)
  · exact .ordinary (.localInstruction (operation_checked ordinary))

theorem fragment_next {s : Cpu} {i : Instr} (checked : admitted i = true) (live : s.ms = none)
    (after : (step i s).ms = none) (linear : Crypto.X86_64.linear i = true) :
    (step i s).rip = s.rip + BitVec.ofNat 64 i.len := by
  rcases Bool.or_eq_true_iff.mp checked with idle | ordinary
  · have same : i = nop := of_decide_eq_true idle
    subst i
    exact congrArg Cpu.rip (step_nop none (by simp [Live, Cpu.stopped, live]) rfl)
  · exact (operation_checked ordinary).next_pc live after linear

def checkedFragment (fast : Bool) (off : Nat) : List Instr → Bool
  | [] => true
  | i :: tail =>
    decide (decodeAt decodeChunk (instructions fast) off = some i ∧ off + i.len ≤ byteLength (instructions fast) ∧ off < 2 ^ 64) &&
      admitted i && (tail.isEmpty || Crypto.X86_64.linear i) && checkedFragment fast (off + i.len) tail

theorem WrapperReplay.keeps_code {fast : Bool} {base address : Val} {a : Authority} {s t : Cpu} {events : List Crypto.X86_64.Event}
    (run : WrapperReplay fast base a s events t) {bytes : List (Array UInt8)}
    (rights : CodeAuthority bytes address a) (loadedImage : loaded bytes address s) : loaded bytes address t := by
  intro j valid
  have forbidden := rights.separate _ (rights.code j valid).2
  unfold loaded at loadedImage
  exact (congrArg UInt8.ofBitVec (run.keeps_unwritable _ forbidden)).trans (loadedImage j valid)

open Crypto.X25519.Mul.X86_64 (publicEvents)

def DataGrants (authority : Authority) : List Instr → Cpu → Prop
  | [], _ => True
  | i :: tail, s =>
    (∃ events, accesses s i = some events ∧
      ∀ a ∈ events, ∀ p, DataByte a p → canonical p = true ∧
        (if a.write then authority.writable p else authority.readable p)) ∧
      DataGrants authority tail (step i s)

theorem data_grants_append (authority : Authority) (a b : List Instr) (s : Cpu) :
    DataGrants authority (a ++ b) s ↔ DataGrants authority a s ∧ DataGrants authority b (execute a s) := by
  induction a generalizing s with
  | nil => simp [DataGrants, execute]
  | cons i as ih =>
    simp only [List.cons_append, DataGrants, ih, execute, List.foldl_cons, and_assoc]

theorem grants_of_ordinary {authority : Authority} {ops : List Instr} {s : Cpu}
    (grants : Crypto.Poly1305.X86_64.DataGrants authority ops s) :
    DataGrants authority ops s := by
  induction ops generalizing s with
  | nil => trivial
  | cons head rest ih =>
    obtain ⟨⟨events, read, permits⟩, tail⟩ := grants
    refine ⟨?_, ih tail⟩
    by_cases idle : head = nop
    · exact ⟨[], by simp [accesses, idle], by simp⟩
    · exact ⟨events, by simpa [accesses, idle] using read, permits⟩

set_option maxRecDepth 15000 in
theorem replay_fragment_events {fast : Bool} {base : Val} {a : Authority} {s : Cpu} {off : Nat} {ops : List Instr}
    (checked : checkedFragment fast off ops = true)
    (pc : s.rip = base + BitVec.ofNat 64 off) (code : loaded (instructions fast) base s)
    (rights : CodeAuthority (instructions fast) base a) (grants : DataGrants a ops s)
    (live : (execute ops s).ms = none) :
    WrapperReplay fast base a s (publicEvents ops s) (execute ops s) := by
  induction ops generalizing s off with
  | nil => exact .nil _
  | cons i tail ih =>
    simp only [checkedFragment, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨fetched, shape⟩, straight⟩, remaining⟩ := checked
    obtain ⟨⟨data, reads, permitted⟩, later⟩ := grants
    have fetchGranted : ∀ p, DataByte ⟨false, s.rip, i.len⟩ p → canonical p = true ∧ a.executable p := by
      rintro _ ⟨j, bound, rfl⟩
      change j < i.len at bound
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact rights.code _ (by omega)
    have entry : PermittedAccesses a s i data := ⟨fetchGranted, permitted⟩
    have stepLive := execute_live_before _ _ live
    have form := fragment_form shape
    have found := fetch_loaded code pc fetched.2.2 fetched.1
    have localStep : WrapperReplay fast base a s [(s.rip, i, data)] (step i s) :=
      .step stepLive found form reads entry (.nil _)
    have current : (Crypto.Poly1305.X86_64.localAccesses s i).getD [] = data := by
      by_cases idle : i = nop
      · subst i
        have h : data = [] := (Option.some.inj (by simpa [accesses] using reads)).symm
        subst data
        rfl
      · rw [show Crypto.Poly1305.X86_64.localAccesses s i = some data from
          (by simpa [accesses, idle] using reads), Option.getD_some]
    cases tail with
    | nil =>
      simpa only [publicEvents, current] using localStep
    | cons j js =>
      have nextLive := execute_live_before (j :: js) (step i s) live
      have nextPc := fragment_next shape stepLive nextLive (by simpa using straight)
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at nextPc
      have rest := ih remaining nextPc (localStep.keeps_code rights code) later live
      simpa only [publicEvents, current] using WrapperReplay.step stepLive found form reads entry rest

theorem replay_fragment {fast : Bool} {base : Val} {a : Authority} {s : Cpu} {off : Nat} {ops : List Instr}
    (checked : checkedFragment fast off ops = true)
    (pc : s.rip = base + BitVec.ofNat 64 off) (code : loaded (instructions fast) base s)
    (rights : CodeAuthority (instructions fast) base a) (grants : DataGrants a ops s)
    (live : (execute ops s).ms = none) :
    ∃ events, WrapperReplay fast base a s events (execute ops s) :=
  ⟨publicEvents ops s, replay_fragment_events checked pc code rights grants live⟩

theorem entry_span (fast : Bool) : checkedFragment fast 0 entry = true := by cases fast <;> decide +kernel

end Crypto.BlsFpInverse.X86_64.Standard
