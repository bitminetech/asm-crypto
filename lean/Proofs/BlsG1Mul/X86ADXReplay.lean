import Proofs.BlsG1Mul.X86ADXLinked
import Proofs.P256PointMul.X86Replay

namespace Crypto.BlsG1Mul.Standard.X86_64.ADX

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (DataByte Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants localAccesses operationChecked operation_checked execute_live_before)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.PointMul.X86_64 (ParentForm negate observes decodeChunk)
open Crypto.Keccak256 (decodeSequence instructionAt)

def instructions := Crypto.BlsG1MulProfileImage.x86ADXInstructions
def decodeAt := instructionAt (decodeSequence decodeChunk Instr.len (byteLength instructions) 0 instructions)

set_option maxRecDepth 19000
set_option maxHeartbeats 11000000

private abbrev variableShift := Crypto.X25519.Invert.X86_64.shiftByCL

private def decrement : Instr := ⟨.un .dec .q (.reg .r12), 3⟩

def fragmentForm (i : Instr) : Bool :=
  decide (i = negate ∨ i = variableShift ∨ i = decrement) || operationChecked i.op

private theorem form_checked {i : Instr} (ok : fragmentForm i = true) : ParentForm i := by
  rcases Bool.or_eq_true_iff.mp ok with special | regular
  · obtain h | h | h := of_decide_eq_true special
    · exact .negate h
    · exact .ordinary (.variableShift h)
    · subst i
      exact .ordinary (.localInstruction (.scalar ⟨.count false .q (.reg .r12), rfl⟩))
  · exact .ordinary (.localInstruction (operation_checked regular))

theorem form_next {i : Instr} {s : Cpu} (ok : fragmentForm i = true)
    (live : s.ms = none) (after : (X86.step i s).ms = none) (linear : Crypto.X86_64.linear i = true) :
    (X86.step i s).rip = s.rip + BitVec.ofNat 64 i.len := by
  rcases Bool.or_eq_true_iff.mp ok with special | regular
  · obtain h | h | h := of_decide_eq_true special
    · exact (Crypto.BlsFpNeg.X86_64.LocalForm.negate h).next_pc live after linear
    · subst i
      exact (Crypto.X25519.Invert.X86_64.shift_data s live).2.1
    · subst i
      exact Crypto.X86_64.linear_pc ⟨.count false .q (.reg .r12), rfl⟩ live after linear
  · exact (operation_checked regular).next_pc live after linear

theorem observes_eq (s : Cpu) (i : Instr) : observes s i = localAccesses s i := by
  by_cases yes : i = negate
  · subst i
    rfl
  · exact if_neg yes

def checkFragment : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: tail =>
    decide (decodeAt off = some i ∧ off + i.len ≤ byteLength instructions ∧ off < 2 ^ 64) &&
      fragmentForm i && (tail.isEmpty || Crypto.X86_64.linear i) && checkFragment (off + i.len) tail

def parentTrace : List Instr → Cpu → List Event
  | [], _ => []
  | i :: rest, s => (s.rip, i, (observes s i).getD []) :: parentTrace rest (X86.step i s)

private theorem fetch_rights {base : Val} {a : Authority} {s : Cpu} {off : Nat} {i : Instr}
    (rights : CodeAuthority instructions base a) (pc : s.rip = base + BitVec.ofNat 64 off)
    (fits : off + i.len ≤ byteLength instructions) :
    ∀ p, DataByte ⟨false, s.rip, i.len⟩ p → canonical p = true ∧ a.executable p := by
  rintro _ ⟨j, inside, rfl⟩
  change j < i.len at inside
  rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact rights.code _ (by omega)

theorem fragment_replay {base : Val} {a : Authority} {s : Cpu} {off : Nat} {ops : List Instr}
    (verified : checkFragment off ops = true)
    (pc : s.rip = base + BitVec.ofNat 64 off) (code : loaded instructions base s)
    (rights : CodeAuthority instructions base a) (data : DataGrants a ops s)
    (live : (execute ops s).ms = none) :
    LinkedReplay (family base) a s (parentTrace ops s) (execute ops s) := by
  induction ops generalizing s off with
  | nil => exact .nil _
  | cons i tail ih =>
    simp only [checkFragment, Bool.and_eq_true, decide_eq_true_eq] at verified
    obtain ⟨⟨⟨⟨parsed, fits, bound⟩, shape⟩, sequential⟩, rest⟩ := verified
    obtain ⟨⟨events, observed, grants⟩, remaining⟩ := data
    have access : PermittedAccesses a s i events := ⟨fetch_rights rights pc fits, grants⟩
    have prior := execute_live_before (i :: tail) s live
    have fetched := fetch_loaded code pc bound parsed
    have seen : observes s i = some events := by rw [observes_eq]; exact observed
    have form : ParentForm i := form_checked shape
    have attach {out : Cpu} {ev : List Event} (later : LinkedReplay (family base) a (X86.step i s) ev out) :
        LinkedReplay (family base) a s ((s.rip, i, events) :: ev) out :=
      LinkedReplay.step (family := family base) (r := Image.main)
        prior fetched form seen access later
    cases tail with
    | nil => simpa only [parentTrace, seen, Option.getD_some] using (attach (.nil _))
    | cons j js =>
      have following := execute_live_before (j :: js) (X86.step i s) live
      have counter := form_next shape prior following (by simpa using sequential)
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at counter
      have loadedAfter := (attach (.nil _)).keeps_code ⟨rights.code, rights.separate⟩ code
      have later := ih rest counter loadedAfter remaining live
      simpa only [parentTrace, seen, Option.getD_some] using attach later


#print axioms fragment_replay
end Crypto.BlsG1Mul.Standard.X86_64.ADX
