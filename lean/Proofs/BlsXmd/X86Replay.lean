import Proofs.BlsXmd.X86Fetched

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
namespace Crypto.BlsXmd.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event DataByte platformState)
open Crypto.X86_64.Linked (Family LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.HMACSHA256.X86_64 (localAccesses PermittedAccesses copyByte rangeEvents)
open Crypto.Keccak256 (byteLength)

open Crypto.X86_64 (linear)
open Crypto.Poly1305.X86_64 (scalarShape)

def checkSequence (part : Section) : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: tail =>
    decide (off < 2 ^ 64 ∧
      Crypto.X86_64.FieldReplay.decodeAt decodeChunk (chunks part) off = some i) &&
      (scalarShape i.op).isSome && (tail.isEmpty || linear i) &&
      checkSequence part (off + i.len) tail

def Ready (authority : Authority) : Cpu → List Instr → Prop
  | _, [] => True
  | s, i :: tail => s.ms = none ∧
      (∃ a, localAccesses s i = some a ∧ PermittedAccesses authority s i a) ∧
      Ready authority (step i s) tail

theorem replay_sequence {part : Section} {base : Val} {authority : Authority}
    {ops : List Instr} {off : Nat} {s : Cpu}
    (check : checkSequence part off ops = true)
    (pc : s.rip = base + BitVec.ofNat 64 off)
    (text : CodeAuthority (chunks part) base authority) (code : loaded (chunks part) base s)
    (ready : Ready authority s ops) :
    ∃ events, LinkedReplay (family part base) authority s events (X86.run ops s) ∧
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

#print axioms replay_sequence

end Crypto.BlsXmd.X86_64
