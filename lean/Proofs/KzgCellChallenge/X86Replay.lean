import Proofs.KzgCellChallenge.X86Fetched
import Proofs.Poly1305.X86Fragments

set_option autoImplicit false

namespace Crypto.Kzg.CellChallenge.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event linear)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Poly1305.X86_64 (scalarShape)

def multiplier : X86.Op → Bool
  | .imulr .q _ (.reg _) (some _) => true
  | _ => false

def supported (i : Instr) : Bool :=
  (scalarShape i.op).isSome || multiplier i.op || decide (i = reverseOp) || decide (i = payloadShift)

theorem supported_form {i : Instr} (holds : supported i = true) :
    Crypto.X86_64.ScalarLeaf i ∨ (∃ d r imm len, i = ⟨.imulr .q d (.reg r) (some imm), len⟩) ∨
      i = reverseOp ∨ i = payloadShift := by
  simp only [supported, Bool.or_eq_true, decide_eq_true_eq] at holds
  rcases holds with ((scalar | mult) | rev) | shl
  · obtain ⟨⟨shape, eq⟩, _⟩ := Option.isSome_iff_exists.mp scalar
    exact .inl ⟨shape, eq⟩
  · apply Or.inr
    apply Or.inl
    rcases i with ⟨op, len⟩
    cases op <;> simp only [multiplier, Bool.false_eq_true] at mult
    case imulr sz dst src imm =>
      cases sz <;> cases src <;> cases imm <;> simp_all [multiplier]
      case q.reg.some r high value => cases high <;> simp_all
  · exact .inr (.inr (.inl rev))
  · exact .inr (.inr (.inr shl))

def eventsFor : List Instr → Cpu → List Event
  | [], _ => []
  | op :: rest, s => (s.rip, op, (observes s op).getD []) :: eventsFor rest (step op s)

def checkSequence (image : Image) : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: tail =>
    decide (off < 2 ^ 64 ∧
      Crypto.X86_64.FieldReplay.decodeAt decodeChunk (chunks image) off = some i) &&
      supported i && (tail.isEmpty || linear i) &&
      checkSequence image (off + i.len) tail

def Ready (authority : Authority) : Cpu → List Instr → Prop
  | _, [] => True
  | s, i :: tail => s.ms = none ∧
      (∃ a, observes s i = some a ∧ PermittedAccesses authority s i a) ∧
      Ready authority (step i s) tail

theorem replay_sequence {image : Image} {base : Val} {authority : Authority}
    {ops : List Instr} {off : Nat} {s : Cpu}
    (check : checkSequence image off ops = true)
    (pc : s.rip = base + BitVec.ofNat 64 off)
    (text : CodeAuthority (chunks image) base authority) (code : loaded (chunks image) base s)
    (ready : Ready authority s ops) :
    ∃ events, LinkedReplay (family image base) authority s events (X86.run ops s) ∧
      events.length = ops.length ∧ events = eventsFor ops s := by
  induction ops generalizing off s with
  | nil => exact ⟨[], .nil _, rfl, rfl⟩
  | cons i tail ih =>
    simp only [checkSequence, Bool.and_eq_true, decide_eq_true_eq] at check
    obtain ⟨⟨⟨⟨small, parsed⟩, legal⟩, linearTail⟩, further⟩ := check
    obtain ⟨live, ⟨a, shown, rights⟩, rest⟩ := ready
    have choices := supported_form legal
    have form : Form i := by
      rcases choices with scalar | ⟨d, r, imm, len, rfl⟩ | rfl | rfl
      · exact .scalar scalar
      · exact .multiply d r imm len
      · exact .reverse
      · exact .payload
    have head := fetched_step parsed pc small code live form shown rights
    cases tail with
    | nil => exact ⟨_, head, rfl, by simp [eventsFor, shown]⟩
    | cons next tail =>
      have allowed : linear i = true := by simpa using linearTail
      have nextPC : (step i s).rip = s.rip + BitVec.ofNat 64 i.len := by
        rcases choices with scalar | ⟨d, r, imm, len, rfl⟩ | rfl | rfl
        · exact Crypto.X86_64.linear_pc scalar live rest.1 allowed
        · rw [step_imulr _ _ _ _ live (by decide) rfl]
        · exact (word_linear _ live).1
        · exact (word_linear _ live).2
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at nextPC
      obtain ⟨events, ran, len, obs⟩ := ih further nextPC (head.keeps_code text code) rest
      refine ⟨_, head.append ran, ?_, ?_⟩
      · simp [len]
      · simp [eventsFor, shown, obs]

end Crypto.Kzg.CellChallenge.X86_64
