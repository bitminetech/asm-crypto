import Proofs.KzgVerifyBlobKzgProofBatch.X86PointCall
import Proofs.KzgCellChallenge.X86Replay

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 40000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Block
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event linear)
open Crypto.X86_64.Linked (Family LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk)
open Crypto.Kzg.CellChallenge.X86_64 (observes supported supported_form eventsFor Ready word_linear)
open Crypto.ChaCha20.X86_64 (execute)


open Crypto.Kzg.CellChallenge.X86_64 (Form)
open Crypto.X86_64 (platformState)

inductive Kind : Instr → Prop
  | basic {i : Instr} (form : Form i) : Kind i
  | shift (r : GPR) (k : BitVec 8) (len : Nat) (nz : Flags.shiftCount .q k ≠ 0) :
      Kind ⟨.shift .shl .q (.reg r) (.imm8 k),len⟩

def shifted (i : Instr) := match i.op with
  | .shift .shl .q (.reg _) (.imm8 n) => decide (Flags.shiftCount .q n ≠ 0)
  | _ => false

theorem classify {i : Instr} (legal : (supported i || shifted i) = true) : Kind i := by
  simp only [Bool.or_eq_true] at legal
  rcases legal with a | b
  · apply Kind.basic
    rcases supported_form a with scalar | ⟨d,r,imm,len,rfl⟩ | rfl | rfl
    · exact .scalar scalar
    · exact .multiply d r imm len
    · exact .reverse
    · exact .payload
  · rcases i with ⟨op,len⟩
    unfold shifted at b
    split at b
    · rename_i r n eq
      simp only at eq
      subst op
      exact .shift _ _ _ (of_decide_eq_true b)
    · cases b

def family (image : List (Array UInt8)) (base : Val) : Family Unit where
  bytes := fun _ => image
  address := fun _ => base
  decoder := fun _ => decodeChunk
  form := fun _ => Kind
  observes := fun _ => observes
  observes_overlay := fun _ => Crypto.Kzg.CellChallenge.X86_64.observes_overlay
  memory_effect := by
    intro r i form s other data live obs reads
    cases form with
    | basic h =>
      exact (PointArgs.family image base).memory_effect (r := ()) h s other data live obs reads
    | shift d k len nz =>
      rw [step_shift_reg_nonzero _ _ _ _ live nz,
        step_shift_reg_nonzero (s := {s with mem := other}) _ _ _ _ live nz]
      exact ⟨.none, fun _ empty => empty.elim, rfl, rfl⟩
  platform := by
    intro r i form s live
    cases form with
    | basic h => exact (PointArgs.family image base).platform (r := ()) h s live
    | shift d k len nz =>
      rw [step_shift_reg_nonzero _ _ _ _ live nz]
      have df (a b : Val) (count : Nat) (c o f : Bool) (flags : Flags) :
          (Flags.shiftFlags .shl .q a b count c o f flags).df = flags.df := rfl
      simp [platformState, df]

theorem advance {i : Instr} {s : Cpu} (legal : (supported i || shifted i) = true) (live : s.ms = none)
    (after : (step i s).ms = none) (allowed : linear i = true) :
    (step i s).rip = s.rip + BitVec.ofNat 64 i.len := by
  simp only [Bool.or_eq_true] at legal
  rcases legal with a | b
  · rcases supported_form a with scalar | ⟨d,r,imm,len,rfl⟩ | rfl | rfl
    · exact Crypto.X86_64.linear_pc scalar live after allowed
    · rw [step_imulr _ _ _ _ live (by decide) rfl]
    · exact (word_linear _ live).1
    · exact (word_linear _ live).2
  · rcases i with ⟨op,len⟩
    unfold shifted at b
    split at b
    · rename_i r n eq
      simp only at eq
      subst op
      rw [step_shift_reg_nonzero _ _ _ _ live (of_decide_eq_true b)]
    · cases b

def checkSequence (image : List (Array UInt8)) : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: tail =>
    decide (off < 2 ^ 64 ∧
      Crypto.X86_64.FieldReplay.decodeAt decodeChunk image off = some i) &&
      (supported i || shifted i) && (tail.isEmpty || linear i) &&
      checkSequence image (off + i.len) tail

theorem replay_sequence {image : List (Array UInt8)} {base : Val} {authority : Authority}
    {ops : List Instr} {off : Nat} {s : Cpu}
    (check : checkSequence image off ops = true)
    (pc : s.rip = base + BitVec.ofNat 64 off)
    (text : CodeAuthority image base authority) (code : loaded image base s)
    (ready : Ready authority s ops) :
    ∃ events, LinkedReplay (family image base) authority s events (X86.run ops s) ∧
      events.length = ops.length ∧ events = eventsFor ops s := by
  induction ops generalizing off s with
  | nil => exact ⟨[], .nil _, rfl, rfl⟩
  | cons i tail ih =>
    simp only [checkSequence, Bool.and_eq_true, decide_eq_true_eq] at check
    obtain ⟨⟨⟨⟨small, parsed⟩, legal⟩, linearTail⟩, further⟩ := check
    obtain ⟨live, ⟨a, shown, rights⟩, rest⟩ := ready
    have form := classify legal
    have head : LinkedReplay (family image base) authority s [(s.rip,i,a)] (step i s) :=
      .step (family := family image base) (r := ()) live (fetch_loaded code pc small parsed)
        form shown rights (.nil _)
    cases tail with
    | nil => exact ⟨_, head, rfl, by simp [eventsFor, shown]⟩
    | cons next tail =>
      have allowed : linear i = true := by simpa using linearTail
      have nextPC : (step i s).rip = s.rip + BitVec.ofNat 64 i.len := by
        exact advance legal live rest.1 allowed
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at nextPC
      obtain ⟨events, ran, len, obs⟩ := ih further nextPC (head.keeps_code text code) rest
      refine ⟨_, head.append ran, ?_, ?_⟩
      · simp [len]
      · simp [eventsFor, shown, obs]



#print axioms classify
#print axioms advance
#print axioms replay_sequence
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Block
