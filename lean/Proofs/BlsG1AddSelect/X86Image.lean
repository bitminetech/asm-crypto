import Proofs.BlsG1Add.X86StandardFragments

set_option autoImplicit false
set_option maxRecDepth 42000

namespace Crypto.BlsG1AddSelect.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.X86_64.Linked (Family LinkedReplay CodeAuthority)
open Crypto.P256.ModAdd.X86_64 (DataGrants)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_live_before)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG1Add (x86SelectInstructions)
open Crypto.BlsG1Add.X86_64 (selector)
open Crypto.BlsG1Add.Standard.X86_64 (checkSelector selector_local_form selectDecodeAt select_decode_eq wrapperEvents)
open Crypto.BlsG1Double.Standard.X86_64 (wrapper_observes)

private abbrev original := Crypto.BlsG1Add.Standard.X86_64.family 0#64

/-- The local selector's contract needs only its own image. -/
def family (base : Val) : Family Unit where
  bytes _ := x86SelectInstructions
  address _ := base
  decoder _ := original.decoder .selector
  form _ := original.form .selector
  observes _ := original.observes .selector
  observes_overlay _ := original.observes_overlay .selector
  memory_effect := original.memory_effect
  platform := original.platform

theorem selector_replay {base : Val} {a : Authority} {s : Cpu} {off : Nat} {ops : List Instr}
    (checked : checkSelector off ops = true) (pc : s.rip = base + BitVec.ofNat 64 off)
    (mapped : loaded x86SelectInstructions (base) s) (code : CodeAuthority x86SelectInstructions (base) a)
    (data : DataGrants a ops s) (live : (execute ops s).ms = none) :
    ∃ events, LinkedReplay (family base) a s events (execute ops s) ∧
      events.length = ops.length ∧ events = wrapperEvents ops s := by
  induction ops generalizing s off with
  | nil => exact ⟨[], .nil _, rfl, rfl⟩
  | cons i tail ih =>
    simp only [checkSelector, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨⟨parsed, fits, bound⟩, member⟩, linear⟩, rest⟩ := checked
    obtain ⟨⟨accesses, observed, grants⟩, later⟩ := data
    have fetchAllowed : ∀ p, DataByte ⟨false, s.rip, i.len⟩ p → canonical p = true ∧ a.executable p := by
      intro p seen
      obtain ⟨j, width, rfl⟩ := seen
      change j < i.len at width
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact code.code _ (by omega)
    have allowed : PermittedAccesses a s i accesses := ⟨fetchAllowed, grants⟩
    have current := execute_live_before (i :: tail) s live
    obtain ⟨j, hit, eq⟩ := List.any_eq_true.mp member
    have present : i ∈ selector := (of_decide_eq_true eq).symm ▸ hit
    obtain ⟨localForm, noCall⟩ := selector_local_form present
    have exactOp : selectDecodeAt off = some i := (select_decode_eq off).trans parsed
    have fetched := fetch_loaded mapped pc bound exactOp
    have stepped : LinkedReplay (family base) a s [(s.rip, i, accesses)] (step i s) := by
      exact LinkedReplay.step (family := family base) (r := ()) current fetched (.wrapper localForm noCall)
        ((wrapper_observes s i noCall).trans observed) allowed (.nil _)
    cases tail with
    | nil => exact ⟨_, stepped, rfl,by simp [wrapperEvents,observed]⟩
    | cons j js =>
      have nextLive := execute_live_before (j :: js) (step i s) live
      have nextPC := localForm.next_pc current nextLive (by simpa using linear)
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at nextPC
      obtain ⟨after, replay, len, seen⟩ := ih rest nextPC (stepped.keeps_code code mapped) later live
      exact ⟨_, stepped.append replay, by simp [len],by simp [wrapperEvents,observed,seen]⟩

end Crypto.BlsG1AddSelect.X86_64
