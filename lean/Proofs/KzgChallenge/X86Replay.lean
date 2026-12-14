import Proofs.KzgChallenge.X86Capacity
import Proofs.KzgChallenge.X86Fetched
import Proofs.Poly1305.X86Fragments

set_option autoImplicit false

namespace Crypto.Kzg.Challenge.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event linear)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (localAccesses PermittedAccesses saveCode rangeEvents)
open Crypto.Poly1305.X86_64 (scalarShape)

def checkSequence (image : Image) : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: tail =>
    decide (off < 2 ^ 64 ∧
      Crypto.X86_64.FieldReplay.decodeAt decodeChunk (chunks image) off = some i) &&
      (scalarShape i.op).isSome && (tail.isEmpty || linear i) &&
      checkSequence image (off + i.len) tail

def Ready (authority : Authority) : Cpu → List Instr → Prop
  | _, [] => True
  | s, i :: tail => s.ms = none ∧
      (∃ a, localAccesses s i = some a ∧ PermittedAccesses authority s i a) ∧
      Ready authority (step i s) tail

set_option maxHeartbeats 3000000 in
theorem checked_fragment (image : Image) (f : Fragment) :
    checkSequence image f.offset (decodedFragment f) = true := by
  cases image <;> cases f <;> decide +kernel

set_option maxHeartbeats 3000000 in
theorem checked_entry_parts (image : Image) :
    checkSequence image 0 (saveCode .key) = true ∧ checkSequence image 27 metadataCode = true ∧
      checkSequence image 64 domainCode = true ∧ checkSequence image 108 blobArguments = true := by
  cases image <;> decide +kernel

set_option maxHeartbeats 3000000 in
theorem checked_capacity_paths (image : Image) :
    checkSequence image 14 Qualified.guardCode = true ∧
    checkSequence image 162 [⟨.jmp (.rel 5#64), 2⟩] = true ∧
    checkSequence image 164 Qualified.rejectCode = true := by
  cases image <;> decide +kernel

theorem replay_sequence {image : Image} {base : Val} {authority : Authority}
    {ops : List Instr} {off : Nat} {s : Cpu}
    (check : checkSequence image off ops = true)
    (pc : s.rip = base + BitVec.ofNat 64 off)
    (text : CodeAuthority (chunks image) base authority) (code : loaded (chunks image) base s)
    (ready : Ready authority s ops) :
    ∃ events, LinkedReplay (family image base) authority s events (X86.run ops s) ∧
      events.length = ops.length ∧ events = rangeEvents ops s := by
  induction ops generalizing off s with
  | nil => exact ⟨[], .nil _, rfl, rfl⟩
  | cons i tail ih =>
    simp only [checkSequence, Bool.and_eq_true, decide_eq_true_eq] at check
    obtain ⟨⟨⟨⟨small, parsed⟩, legal⟩, linearTail⟩, further⟩ := check
    obtain ⟨live, ⟨a, shown, rights⟩, rest⟩ := ready
    obtain ⟨⟨shape, eq⟩, _⟩ := Option.isSome_iff_exists.mp legal
    let scalar : Crypto.X86_64.ScalarLeaf i := ⟨shape, eq⟩
    have head := fetched_step parsed pc small code live (.scalar scalar) shown rights
    cases tail with
    | nil => exact ⟨_, head, rfl, by simp [rangeEvents, shown]⟩
    | cons next tail =>
      have allowed : linear i = true := by simpa using linearTail
      have nextPC := Crypto.X86_64.linear_pc scalar live rest.1 allowed
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at nextPC
      obtain ⟨events, ran, len, obs⟩ := ih further nextPC (head.keeps_code text code) rest
      refine ⟨_, head.append ran, ?_, ?_⟩
      · simp [len]
      · simp [rangeEvents, shown, obs]

end Crypto.Kzg.Challenge.X86_64
