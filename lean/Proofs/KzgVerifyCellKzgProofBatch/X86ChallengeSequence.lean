import Proofs.KzgVerifyCellKzgProofBatch.X86ChallengeScale

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 3000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Challenge

open X86 Crypto.Baseline
open Crypto.X86_64 (Event linear)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk)
open Crypto.Kzg.CellChallenge.X86_64 (observes supported)
open Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64

def extra (i : Instr) : Option Scale :=
  if i = multiply keys then some keys else if i = multiply rows then some rows else none

def data (s : Cpu) (i : Instr) :=
  match extra i with
  | none => observes s i
  | some k => some (operand k s)

def eventsFor : List Instr → Cpu → List Event
  | [], _ => []
  | i :: ops, s => (s.rip,i,(data s i).getD []) :: eventsFor ops (X86.step i s)

def Rights (authority : Authority) : Cpu → List Instr → Prop
  | _, [] => True
  | s, i :: tail => s.ms = none ∧
      (∃ a, data s i = some a ∧ PermittedAccesses authority s i a) ∧
      Rights authority (X86.step i s) tail

private theorem classify {i : Instr}
    (legal : (supported i || Block.shifted i || decide (i = multiply keys) || decide (i = multiply rows)) = true) :
    (match extra i with
    | none => Block.Kind i
    | some k => i = multiply k) := by
  by_cases a : i = multiply keys
  · simp only [extra, if_pos a]
    exact a
  by_cases b : i = multiply rows
  · simp only [extra, if_neg a, if_pos b]
    exact b
  simp only [extra, if_neg a, if_neg b]
  exact Block.classify (by simpa only [a,b,decide_false,Bool.or_false] using legal)

private theorem advance {i : Instr} {s : Cpu}
    (legal : (supported i || Block.shifted i || decide (i = multiply keys) || decide (i = multiply rows)) = true)
    (live : s.ms = none) (after : (X86.step i s).ms = none) (allowed : linear i = true) :
    (X86.step i s).rip = s.rip + BitVec.ofNat 64 i.len := by
  simp only [Bool.or_eq_true,decide_eq_true_eq] at legal
  rcases legal with (normal | rfl) | rfl
  · exact Block.advance (by simpa only [Bool.or_eq_true] using normal) live after allowed
  · rw [multiply,step_imulr _ _ _ _ live rfl rfl]
  · rw [multiply,step_imulr _ _ _ _ live rfl rfl]

def checkSequence (image : List (Array UInt8)) : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: tail =>
    decide (off < 2 ^ 64 ∧
      Crypto.X86_64.FieldReplay.decodeAt decodeChunk image off = some i) &&
      (supported i || Block.shifted i || decide (i = multiply keys) || decide (i = multiply rows)) && (tail.isEmpty || linear i) &&
      checkSequence image (off + i.len) tail

theorem replay_sequence {image : List (Array UInt8)} {base : Val} {authority : Authority}
    {ops : List Instr} {off : Nat} {s : Cpu}
    (check : checkSequence image off ops = true)
    (pc : s.rip = base + BitVec.ofNat 64 off)
    (text : CodeAuthority image base authority) (code : loaded image base s)
    (ready : Rights authority s ops) :
    ∃ events, LinkedReplay (family image base) authority s events (X86.run ops s) ∧
      events.length = ops.length ∧ events = eventsFor ops s := by
  induction ops generalizing off s with
  | nil => exact ⟨[], .nil _, rfl, rfl⟩
  | cons i tail ih =>
    simp only [checkSequence, Bool.and_eq_true, decide_eq_true_eq] at check
    obtain ⟨⟨⟨⟨small, parsed⟩, legal⟩, linearTail⟩, further⟩ := check
    obtain ⟨live, ⟨a, shown, rights⟩, rest⟩ := ready
    have form := classify legal
    have head : LinkedReplay (family image base) authority s [(s.rip,i,a)] (X86.step i s) :=
      .step (family := family image base) (r := extra i) live (fetch_loaded code pc small parsed)
        form shown rights (.nil _)
    cases tail with
    | nil => exact ⟨_, head, rfl, by simp [eventsFor, shown]⟩
    | cons next tail =>
      have allowed : linear i = true := by simpa using linearTail
      have nextPC : (X86.step i s).rip = s.rip + BitVec.ofNat 64 i.len := by
        exact advance legal live rest.1 allowed
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at nextPC
      obtain ⟨events, ran, len, obs⟩ := ih further nextPC (head.keeps_code text code) rest
      refine ⟨_, head.append ran, ?_, ?_⟩
      · simp [len]
      · simp [eventsFor, shown, obs]

#print axioms replay_sequence
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Challenge
