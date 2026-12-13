import Proofs.BlsG2Compress.X86ToBytes
import Proofs.BlsFp2SignBit.X86StandardEqual

namespace Crypto.BlsG2Compress.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event MemoryEffect ReadsAgree ObservedByte platformState)
open Crypto.X86_64.Linked (Family LinkedReplay)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.BlsFp2SignBit.X86_64.StandardCall (childAuthority)

inductive LeafImage
  | wrapper
  | toBytes (image : Crypto.BlsFpToBytes.X86_64.StandardCall.Image)
  | signBit (image : Crypto.BlsFp2SignBit.X86_64.StandardCall.Image)

def LeafImage.image : LeafImage → Image
  | .wrapper => .wrapper
  | .toBytes r => .toBytes r
  | .signBit r => .sign r

def LeafImage.address (base : Val) : LeafImage → Val
  | .wrapper => base
  | .toBytes i => i.address (Callee.toHigh.base base)
  | .signBit i => i.address (Callee.signBit.base base)

def LeafImage.decoder : LeafImage → Array UInt8 → Option Instr
  | .wrapper => decodeChunk
  | .toBytes i => i.decoder
  | .signBit i => i.decoder

def LeafImage.observes : LeafImage → Cpu → Instr → Option (List DataAccess)
  | .wrapper => wrapperAccesses
  | .toBytes i => i.observes
  | .signBit i => i.observes

inductive LeafForm : LeafImage → Instr → Prop where
  | wrapper {i} : Form () i → LeafForm .wrapper i
  | toBytes {r i} : Crypto.BlsFpToBytes.X86_64.StandardCall.Form r i → LeafForm (.toBytes r) i
  | signBit {r i} : Crypto.BlsFp2SignBit.X86_64.StandardCall.Form r i → LeafForm (.signBit r) i

private theorem LeafForm.effect {base : Val} {r : LeafImage} {i : Instr}
    (form : LeafForm r i) (s : Cpu) (other : Mem) (data : List DataAccess)
    (live : s.ms = none) (observed : r.observes s i = some data) (reads : ReadsAgree data s.mem other) :
    ∃ effect : MemoryEffect, (∀ p, effect.touches p → ObservedByte data true p) ∧
      (step i s).mem = effect.apply s.mem ∧ step i {s with mem := other} = {step i s with mem := effect.apply other} := by
  cases form with
  | wrapper form => exact (family base).memory_effect form s other data live observed reads
  | toBytes form =>
    exact (Crypto.BlsFpToBytes.X86_64.StandardCall.family (Callee.toHigh.base base)).memory_effect form s other data live observed reads
  | signBit form =>
    exact (Crypto.BlsFp2SignBit.X86_64.StandardCall.family (Callee.signBit.base base)).memory_effect form s other data live observed reads

private theorem LeafForm.platform {base : Val} {r : LeafImage} {i : Instr}
    (form : LeafForm r i) (s : Cpu) (live : s.ms = none) : platformState (step i s) = platformState s := by
  cases form with
  | wrapper form => exact (family base).platform form s live
  | toBytes form => exact (Crypto.BlsFpToBytes.X86_64.StandardCall.family (Callee.toHigh.base base)).platform form s live
  | signBit form => exact (Crypto.BlsFp2SignBit.X86_64.StandardCall.family (Callee.signBit.base base)).platform form s live

def leaves (base : Val) : Family LeafImage where
  bytes r := r.image.bytes
  address := LeafImage.address base
  decoder := LeafImage.decoder
  form := LeafForm
  observes := LeafImage.observes
  observes_overlay r s m i := by
    cases r with
    | wrapper => exact (family base).observes_overlay () s m i
    | toBytes r => exact (Crypto.BlsFpToBytes.X86_64.StandardCall.family (Callee.toHigh.base base)).observes_overlay r s m i
    | signBit r => exact (Crypto.BlsFp2SignBit.X86_64.StandardCall.family (Callee.signBit.base base)).observes_overlay r s m i
  memory_effect := LeafForm.effect (base := base)
  platform := LeafForm.platform (base := base)

private theorem parent_grants {parent : Authority} {scope : BorrowScope} {s : Cpu} {i : Instr} {data : List DataAccess}
    (rights : PermittedAccesses (childAuthority parent scope) s i data) : PermittedAccesses parent s i data := by
  refine ⟨fun p h => ⟨(rights.1 p h).1, (rights.1 p h).2.1⟩, ?_⟩
  intro a seen p inside
  obtain ⟨address, grant⟩ := rights.2 a seen p inside
  refine ⟨address, ?_⟩
  cases writing : a.write <;> simp only [writing, Bool.false_eq_true, if_false, if_true, childAuthority] at grant ⊢
  all_goals exact grant.1

theorem lift_wrapper {base : Val} {s t : Cpu} {parent : Authority} {events : List Event}
    (run : LinkedReplay (family base) parent s events t) : LinkedReplay (leaves base) parent s events t := by
  induction run with
  | nil => exact .nil _
  | @step s t r i events data live fetched form observed grants _ ih =>
    cases r
    exact LinkedReplay.step (family := leaves base) (r := LeafImage.wrapper) live fetched (.wrapper form) observed grants ih

theorem lift_to_bytes {base : Val} {s t : Cpu} {parent : Authority} {scope : BorrowScope} {events : List Event}
    (run : LinkedReplay (Crypto.BlsFpToBytes.X86_64.StandardCall.family (Callee.toHigh.base base))
      (childAuthority parent scope) s events t) : LinkedReplay (leaves base) parent s events t := by
  induction run with
  | nil => exact .nil _
  | @step s t r i events data live fetched form observed grants _ ih =>
    exact LinkedReplay.step (family := leaves base) (r := LeafImage.toBytes r) live fetched (.toBytes form)
      observed (parent_grants grants) ih

theorem lift_sign_bit {base : Val} {s t : Cpu} {parent : Authority} {scope : BorrowScope} {events : List Event}
    (run : LinkedReplay (Crypto.BlsFp2SignBit.X86_64.StandardCall.family (Callee.signBit.base base))
      (childAuthority parent scope) s events t) : LinkedReplay (leaves base) parent s events t := by
  induction run with
  | nil => exact .nil _
  | @step s t r i events data live fetched form observed grants _ ih =>
    exact LinkedReplay.step (family := leaves base) (r := LeafImage.signBit r) live fetched (.signBit form)
      observed (parent_grants grants) ih

end Crypto.BlsG2Compress.X86_64
