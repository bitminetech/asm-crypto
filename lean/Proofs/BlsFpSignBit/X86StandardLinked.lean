import Proofs.BlsFpSignBit.X86StandardEntry
import Proofs.BlsFpCanonical.X86StandardLinked
import Proofs.X86_64.LinkedExecution

namespace Crypto.BlsFpSignBit.X86_64.StandardCall

open X86 Crypto.Baseline
open Crypto.BlsFpSignBit.Standard
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event ScalarLeaf MemoryEffect ReadsAgree ObservedByte scalar_memory_effect platformState scalar_platform_frame)
open Crypto.HMACSHA256.X86_64 (localAccesses scalar_accesses localAccesses_overlay)
open Crypto.X86_64.Linked (Family LinkedReplay)

inductive Image
  | wrapper
  | child (r : Crypto.BlsFpCanonical.X86_64.StandardCall.Image)

def Image.bytes : Image → List (Array UInt8)
  | .wrapper => x86Instructions
  | .child r => r.bytes

def Image.address (base : Val) : Image → Val
  | .wrapper => base
  | .child r => r.address (canonicalBase base)

def Image.decoder : Image → Array UInt8 → Option Instr
  | .wrapper => decodeChunk
  | .child r => r.decoder

def wrapperObserves (s : Cpu) (i : Instr) : Option (List DataAccess) :=
  if i = readBorrow then some [] else localAccesses s i

def Image.observes : Image → Cpu → Instr → Option (List DataAccess)
  | .wrapper => wrapperObserves
  | .child r => r.observes

inductive Form : Image → Instr → Prop where
  | scalar {i : Instr} : ScalarLeaf i → Form .wrapper i
  | readFlag : Form .wrapper readBorrow
  | branch (disp : Val) : Form .wrapper ⟨.call (.rel disp), 5⟩
  | child {r : Crypto.BlsFpCanonical.X86_64.StandardCall.Image} {i : Instr} :
      Crypto.BlsFpCanonical.X86_64.StandardCall.LinkedForm r i → Form (.child r) i

private theorem Form.memory_effect {r : Image} {i : Instr} (kind : Form r i) (s : Cpu) (m : Mem)
    (data : List DataAccess) (live : s.ms = none) (observed : r.observes s i = some data)
    (reads : ReadsAgree data s.mem m) :
    ∃ effect : MemoryEffect, (∀ p, effect.touches p → ObservedByte data true p) ∧
      (step i s).mem = effect.apply s.mem ∧ step i {s with mem := m} = {step i s with mem := effect.apply m} := by
  cases kind with
  | scalar known =>
    have different : i ≠ readBorrow := by
      rintro rfl
      obtain ⟨shape, eq⟩ := known
      cases shape <;> cases eq
    change wrapperObserves s i = some data at observed
    rw [wrapperObserves, if_neg different] at observed
    exact scalar_memory_effect i s m data known (scalar_accesses known ▸ observed) reads
  | readFlag =>
    rw [readBorrow, step_setcc_reg .b .rax live, step_setcc_reg .b .rax (by exact live)]
    exact ⟨.none, fun _ h => h.elim, rfl, rfl⟩
  | branch displacement =>
    exact (Crypto.BlsFpCanonical.X86_64.StandardCall.LinkedForm.directCall displacement rfl).memory_effect s m data live observed reads
  | child original => exact original.memory_effect s m data live observed reads

private theorem Form.platform {r : Image} {i : Instr} (kind : Form r i) (s : Cpu) (live : s.ms = none) :
    platformState (step i s) = platformState s := by
  cases kind with
  | scalar known => exact scalar_platform_frame _ s known
  | readFlag => rw [readBorrow, step_setcc_reg .b .rax live]; rfl
  | branch displacement =>
    exact (Crypto.BlsFpCanonical.X86_64.StandardCall.LinkedForm.directCall displacement rfl).platform s live
  | child original => exact original.platform s live

def family (base : Val) : Family Image where
  bytes := Image.bytes
  address := Image.address base
  decoder := Image.decoder
  form := Form
  observes := Image.observes
  observes_overlay r s m i := by
    cases r with
    | wrapper =>
      change wrapperObserves {s with mem := m} i = wrapperObserves s i
      by_cases same : i = readBorrow
      · simp only [wrapperObserves, if_pos same]
      · simpa only [wrapperObserves, if_neg same] using localAccesses_overlay s m i
    | child childImage => exact childImage.observes_overlay s m i
  memory_effect := Form.memory_effect
  platform := Form.platform

theorem lift_child {base : Val} {authority : Authority} {s t : Cpu} {trace : List Event}
    (run : Crypto.BlsFpCanonical.X86_64.StandardCall.LinkedReplay (canonicalBase base) authority s trace t) :
    LinkedReplay (family base) authority s trace t := by
  induction run with
  | nil => exact .nil _
  | @step s t r i events data live fetched form observed grants _ ih =>
    exact .step (r := Image.child r) live fetched (.child form) observed grants ih

end Crypto.BlsFpSignBit.X86_64.StandardCall
