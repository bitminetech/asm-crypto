import Proofs.X25519Invert.X86Boundary
import Proofs.X25519MulStandard.X86Public

namespace Crypto.X25519.Invert.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (DataByte Event)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.Keccak256 (byteLength)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants loaded localAccesses operationChecked operation_checked
  execute_live_before)

def isVariableShift : Instr → Bool
  | ⟨.shift .shr .q (.reg .rax false) .cl, 3⟩ => true
  | _ => false

private theorem variable_shift_eq {i : Instr} (ok : isVariableShift i = true) : i = shiftByCL := by
  unfold isVariableShift at ok
  split at ok
  · rfl
  · contradiction

def formChecked (i : Instr) : Bool := isVariableShift i || operationChecked i.op

def linear (i : Instr) : Bool := isVariableShift i || Crypto.X86_64.linear i

def checkFragment : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: tail =>
    decide (decodeAt off = some i ∧ off + i.len ≤ byteLength instructions ∧ off < 2^64) &&
      formChecked i && (tail.isEmpty || linear i) && checkFragment (off + i.len) tail

private theorem checked_form {i : Instr} (shape : formChecked i = true) : LinkedForm i := by
  rcases Bool.or_eq_true_iff.mp shape with shift | localForm
  · exact .variableShift (variable_shift_eq shift)
  · exact .localInstruction (operation_checked localForm)

private theorem next_pc {i : Instr} {s : Cpu} (form : formChecked i = true)
    (live : s.ms = none) (next : (step i s).ms = none) (seq : linear i = true) :
    (step i s).rip = s.rip + BitVec.ofNat 64 i.len := by
  rcases Bool.or_eq_true_iff.mp seq with shift | ordinary
  · obtain rfl := variable_shift_eq shift
    exact (shift_data s live).2.1
  · rcases Bool.or_eq_true_iff.mp form with shift | form
    · obtain rfl := variable_shift_eq shift
      exact (shift_data s live).2.1
    · exact (operation_checked form).next_pc live next ordinary

private theorem code_after {base : Val} {access : Authority} {s : Cpu} {i : Instr} {events : List DataAccess}
    (entry : CodeAuthority instructions base access) (code : loaded instructions base s)
    (live : s.ms = none) (fetched : Fetched base s i) (form : LinkedForm i)
    (seen : localAccesses s i = some events) (allowed : PermittedAccesses access s i events) :
    loaded instructions base (step i s) :=
  (LinkedReplay.step live fetched form seen allowed (.nil _)).keeps_code entry code

open Crypto.X25519.Mul.Standard.X86_64 (publicEvents)

theorem fragment_replay_observed {base : Val} {access : Authority}
    {s : Cpu} {off : Nat} {ops : List Instr} (check : checkFragment off ops = true)
    (pc : s.rip = base + BitVec.ofNat 64 off) (code : loaded instructions base s)
    (entry : CodeAuthority instructions base access) (data : DataGrants access ops s)
    (live : (execute ops s).ms = none) :
    LinkedReplay base access s (publicEvents ops s) (execute ops s) := by
  induction ops generalizing s off with
  | nil => exact .nil _
  | cons i tail ih =>
    simp only [checkFragment, Bool.and_eq_true, decide_eq_true_eq] at check
    obtain ⟨⟨⟨⟨decoded, fits, bound⟩, shape⟩, linear⟩, rest⟩ := check
    obtain ⟨⟨events, observed, grants⟩, remaining⟩ := data
    have fetchGranted : ∀ p, DataByte ⟨false, s.rip, i.len⟩ p → canonical p = true ∧ access.executable p := by
      intro p seen
      obtain ⟨j, within, rfl⟩ := seen
      change j < i.len at within
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact entry.code _ (by omega)
    have allowed : PermittedAccesses access s i events := ⟨fetchGranted, grants⟩
    have current := execute_live_before (i :: tail) s live
    have form : LinkedForm i := checked_form shape
    have fetched : Fetched base s i := .invert (fetch_loaded pc bound code decoded)
    cases tail with
    | nil =>
      simpa only [publicEvents, observed, Option.getD_some] using
        (LinkedReplay.step current fetched form observed allowed (.nil _))
    | cons j js =>
      have nextLive := execute_live_before (j :: js) (step i s) live
      have nextPC := next_pc shape current nextLive (by simpa using linear)
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at nextPC
      have replay := ih rest nextPC (code_after entry code current fetched form observed allowed) remaining live
      simpa only [publicEvents, observed, Option.getD_some] using
        (LinkedReplay.step current fetched form observed allowed replay)

theorem fragment_replay {base : Val} {access : Authority}
    {s : Cpu} {off : Nat} {ops : List Instr} (check : checkFragment off ops = true)
    (pc : s.rip = base + BitVec.ofNat 64 off) (code : loaded instructions base s)
    (entry : CodeAuthority instructions base access) (data : DataGrants access ops s)
    (live : (execute ops s).ms = none) :
    ∃ events, LinkedReplay base access s events (execute ops s) :=
  ⟨_, fragment_replay_observed check pc code entry data live⟩

end Crypto.X25519.Invert.X86_64
