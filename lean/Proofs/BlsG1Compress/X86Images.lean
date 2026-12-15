import Proofs.BlsG1Compress.X86Fragments
import Proofs.BlsG1Affine.X86Paired
import Proofs.BlsFpToBytes.X86StandardEqual
import Proofs.BlsFpSignBit.X86StandardEqual
import Proofs.BlsFp2SignBit.X86StandardLinked

namespace Crypto.BlsG1Compress.X86_64

local instance ImagesBaselineProfile : Crypto.BlsG1Affine.X86_64.FeatureProfile := ⟨false⟩

set_option maxRecDepth 20000

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event MemoryEffect ReadsAgree ObservedByte platformState)
open Crypto.X86_64.Linked (Family LinkedReplay)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.BlsFp2SignBit.X86_64.StandardCall (childAuthority)

inductive Image where
  | wrapper
  | affineWrapper
  | affineField (image : Crypto.BlsG1Affine.X86_64.FieldImage)
  | toBytes (image : Crypto.BlsFpToBytes.X86_64.StandardCall.Image)
  | signBit (image : Crypto.BlsFpSignBit.X86_64.StandardCall.Image)

def Image.affine : Crypto.BlsG1Affine.X86_64.Image → Image
  | .wrapper => .affineWrapper
  | .field i => .affineField i

def Image.bytes : Image → List (Array UInt8)
  | .wrapper => x86Instructions
  | .affineWrapper => Crypto.BlsG1Affine.x86Instructions
  | .affineField i => (Crypto.BlsG1Affine.X86_64.Image.field i).bytes
  | .toBytes i => i.bytes
  | .signBit i => i.bytes

def Image.address (base : Val) (affineEntry : Cpu) : Image → Val
  | .wrapper => base
  | .affineWrapper => affineEntry.rip
  | .affineField i => (Crypto.BlsG1Affine.X86_64.fieldFamily affineEntry).address i
  | .toBytes i => i.address (Callee.toBytes.base base)
  | .signBit i => i.address (Callee.signBit.base base)

def Image.decoder (affineEntry : Cpu) : Image → Array UInt8 → Option Instr
  | .wrapper => decodeChunk
  | .affineWrapper => Crypto.BlsG1Affine.X86_64.decoder
  | .affineField i => (Crypto.BlsG1Affine.X86_64.fieldFamily affineEntry).decoder i
  | .toBytes i => i.decoder
  | .signBit i => i.decoder

def Image.observes (affineEntry : Cpu) : Image → Cpu → Instr → Option (List DataAccess)
  | .wrapper => wrapperAccesses
  | .affineWrapper => fun s i => match i.op with
    | .call (.rel _) => Crypto.HMACSHA256.X86_64.localAccesses s i
    | _ => Crypto.BlsFpNeg.X86_64.localAccesses s i
  | .affineField i => (Crypto.BlsG1Affine.X86_64.fieldFamily affineEntry).observes i
  | .toBytes i => i.observes
  | .signBit i => i.observes

inductive LinkedForm (affineEntry : Cpu) : Image → Instr → Prop where
  | wrapper {i} : Form () i → LinkedForm affineEntry .wrapper i
  | affine {i} : Crypto.BlsFpNeg.X86_64.LocalForm i → LinkedForm affineEntry .affineWrapper i
  | affineCall (disp : Val) : LinkedForm affineEntry .affineWrapper ⟨.call (.rel disp), 5⟩
  | affineField {r i} : (Crypto.BlsG1Affine.X86_64.fieldFamily affineEntry).form r i →
      LinkedForm affineEntry (.affineField r) i
  | toBytes {r i} : Crypto.BlsFpToBytes.X86_64.StandardCall.Form r i → LinkedForm affineEntry (.toBytes r) i
  | signBit {r i} : Crypto.BlsFpSignBit.X86_64.StandardCall.Form r i → LinkedForm affineEntry (.signBit r) i

private theorem affine_observes {i : Instr} (form : Crypto.BlsFpNeg.X86_64.LocalForm i) (entry s : Cpu) :
    Image.observes entry .affineWrapper s i = Crypto.BlsFpNeg.X86_64.localAccesses s i := by
  cases form with
  | negate same => subst i; rfl
  | scalar known =>
    obtain ⟨op, len⟩ := i
    obtain ⟨form, eq⟩ := known
    change op = form.op at eq
    subst op
    cases form <;> rfl

private theorem LinkedForm.effect {base : Val} {affineEntry : Cpu} {r : Image} {i : Instr}
    (form : LinkedForm affineEntry r i) (s : Cpu) (other : Mem) (data : List DataAccess)
    (live : s.ms = none) (observed : r.observes affineEntry s i = some data)
    (reads : ReadsAgree data s.mem other) :
    ∃ effect : MemoryEffect, (∀ p, effect.touches p → ObservedByte data true p) ∧
      (step i s).mem = effect.apply s.mem ∧ step i {s with mem := other} = {step i s with mem := effect.apply other} := by
  cases form with
  | wrapper form => exact (family base).memory_effect form s other data live observed reads
  | affine form =>
    exact Crypto.BlsFpNeg.X86_64.local_memory_effect i s other data form live
      ((affine_observes form affineEntry s).symm ▸ observed) reads
  | affineCall disp =>
    exact (Crypto.BlsFpCanonical.X86_64.StandardCall.LinkedForm.directCall disp rfl).memory_effect s other data live observed reads
  | affineField form => exact (Crypto.BlsG1Affine.X86_64.fieldFamily affineEntry).memory_effect form s other data live observed reads
  | toBytes form => exact (Crypto.BlsFpToBytes.X86_64.StandardCall.family (Callee.toBytes.base base)).memory_effect form s other data live observed reads
  | signBit form => exact (Crypto.BlsFpSignBit.X86_64.StandardCall.family (Callee.signBit.base base)).memory_effect form s other data live observed reads

private theorem LinkedForm.platform {base : Val} {affineEntry : Cpu} {r : Image} {i : Instr}
    (form : LinkedForm affineEntry r i) (s : Cpu) (live : s.ms = none) :
    platformState (step i s) = platformState s := by
  cases form with
  | wrapper form => exact (family base).platform form s live
  | affine form => exact form.platform s live
  | affineCall disp => exact (Crypto.BlsFpCanonical.X86_64.StandardCall.LinkedForm.directCall disp rfl).platform s live
  | affineField form => exact (Crypto.BlsG1Affine.X86_64.fieldFamily affineEntry).platform form s live
  | toBytes form => exact (Crypto.BlsFpToBytes.X86_64.StandardCall.family (Callee.toBytes.base base)).platform form s live
  | signBit form => exact (Crypto.BlsFpSignBit.X86_64.StandardCall.family (Callee.signBit.base base)).platform form s live

def linked (base : Val) (affineEntry : Cpu) : Family Image where
  bytes := Image.bytes
  address := Image.address base affineEntry
  decoder := Image.decoder affineEntry
  form := LinkedForm affineEntry
  observes := Image.observes affineEntry
  observes_overlay r s m i := by
    cases r with
    | wrapper => exact (family base).observes_overlay () s m i
    | affineWrapper =>
      simp only [Image.observes]
      split
      · exact Crypto.HMACSHA256.X86_64.localAccesses_overlay s m i
      · exact Crypto.BlsFpNeg.X86_64.localAccesses_overlay s m i
    | affineField r => exact (Crypto.BlsG1Affine.X86_64.fieldFamily affineEntry).observes_overlay r s m i
    | toBytes r => exact (Crypto.BlsFpToBytes.X86_64.StandardCall.family (Callee.toBytes.base base)).observes_overlay r s m i
    | signBit r => exact (Crypto.BlsFpSignBit.X86_64.StandardCall.family (Callee.signBit.base base)).observes_overlay r s m i
  memory_effect := LinkedForm.effect (base := base)
  platform := LinkedForm.platform (base := base)

private theorem parent_grants {parent : Authority} {scope : BorrowScope} {s : Cpu} {i : Instr} {data : List DataAccess}
    (rights : PermittedAccesses (childAuthority parent scope) s i data) : PermittedAccesses parent s i data := by
  refine ⟨fun p h => ⟨(rights.1 p h).1, (rights.1 p h).2.1⟩, ?_⟩
  intro a seen p inside
  obtain ⟨address, grant⟩ := rights.2 a seen p inside
  refine ⟨address, ?_⟩
  cases writing : a.write <;> simp only [writing, Bool.false_eq_true, if_false, if_true, childAuthority] at grant ⊢
  all_goals exact grant.1

theorem lift_wrapper {base : Val} {affineEntry s t : Cpu} {parent : Authority} {events : List Event}
    (run : LinkedReplay (family base) parent s events t) : LinkedReplay (linked base affineEntry) parent s events t := by
  induction run with
  | nil => exact .nil _
  | @step s t r i events data live fetched form observed grants _ ih =>
    cases r
    exact LinkedReplay.step (family := linked base affineEntry) (r := Image.wrapper) live fetched (.wrapper form) observed grants ih

private theorem lift_affine_local {base : Val} {entry s t : Cpu} {parent : Authority} {scope : BorrowScope}
    {ops : List Instr} {events : List Event}
    (run : Crypto.X86_64.FieldReplay.Replay Crypto.BlsG1Affine.X86_64.decoder Crypto.BlsG1Affine.x86Instructions
      entry.rip (childAuthority parent scope) s ops events t) : LinkedReplay (linked base entry) parent s events t := by
  induction run with
  | nil => exact .nil _
  | @step s t i ops events data live fetched form observed grants _ ih =>
    exact LinkedReplay.step (family := linked base entry) (r := Image.affineWrapper) live fetched (.affine form) ((affine_observes form entry s).trans observed)
      (parent_grants grants) ih

private theorem lift_affine_field {base : Val} {entry s t : Cpu} {parent : Authority} {scope : BorrowScope}
    {events : List Event}
    (run : LinkedReplay (Crypto.BlsG1Affine.X86_64.fieldFamily entry) (childAuthority parent scope) s events t) :
    LinkedReplay (linked base entry) parent s events t := by
  induction run with
  | nil => exact .nil _
  | @step s t r i events data live fetched form observed grants _ ih =>
    exact LinkedReplay.step (family := linked base entry) (r := Image.affineField r) live fetched (.affineField form) observed (parent_grants grants) ih

theorem lift_affine {base : Val} {entry s t : Cpu} {parent : Authority} {scope : BorrowScope} {events : List Event}
    (run : Crypto.BlsG1Affine.X86_64.Path entry (childAuthority parent scope) s events t) :
    LinkedReplay (linked base entry) parent s events t := by
  induction run with
  | nil => exact .nil _
  | localSegment first _ ih => exact (lift_affine_local first).append ih
  | field first _ ih => exact (lift_affine_field first).append ih
  | @call curr out trace site off live fetched atCall target grants _ ih =>
    rw [← Crypto.BlsG1Affine.X86_64.call_effect site off entry.rip curr live atCall target] at ih
    exact LinkedReplay.step (family := linked base entry) (r := Image.affineWrapper) live fetched (.affineCall _) rfl (parent_grants grants) ih

theorem lift_to_bytes {base : Val} {entry s t : Cpu} {parent : Authority} {scope : BorrowScope} {events : List Event}
    (run : LinkedReplay (Crypto.BlsFpToBytes.X86_64.StandardCall.family (Callee.toBytes.base base))
      (childAuthority parent scope) s events t) : LinkedReplay (linked base entry) parent s events t := by
  induction run with
  | nil => exact .nil _
  | @step s t r i events data live fetched form observed grants _ ih =>
    exact LinkedReplay.step (family := linked base entry) (r := Image.toBytes r) live fetched (.toBytes form) observed (parent_grants grants) ih

theorem lift_sign_bit {base : Val} {entry s t : Cpu} {parent : Authority} {scope : BorrowScope} {events : List Event}
    (run : LinkedReplay (Crypto.BlsFpSignBit.X86_64.StandardCall.family (Callee.signBit.base base))
      (childAuthority parent scope) s events t) : LinkedReplay (linked base entry) parent s events t := by
  induction run with
  | nil => exact .nil _
  | @step s t r i events data live fetched form observed grants _ ih =>
    exact LinkedReplay.step (family := linked base entry) (r := Image.signBit r) live fetched (.signBit form) observed (parent_grants grants) ih

end Crypto.BlsG1Compress.X86_64
