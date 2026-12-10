import Proofs.BlsFp2SignBit.X86StandardSelect
import Proofs.BlsFpSignBit.X86StandardLinked

namespace Crypto.BlsFp2SignBit.X86_64.StandardCall

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event ScalarLeaf MemoryEffect ReadsAgree ObservedByte scalar_memory_effect platformState scalar_platform_frame)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses ScopedAuthority localAccesses scalar_accesses localAccesses_overlay)
open Crypto.X86_64.Linked (Family LinkedReplay)

inductive Image
  | wrapper
  | sign (r : Crypto.BlsFpSignBit.X86_64.StandardCall.Image)

def Image.bytes : Image → List (Array UInt8)
  | .wrapper => x86Instructions
  | .sign r => r.bytes

def Image.address (base : Val) : Image → Val
  | .wrapper => base
  | .sign r => r.address (signBase base)

def Image.decoder : Image → Array UInt8 → Option Instr
  | .wrapper => decodeChunk
  | .sign r => r.decoder

def Image.observes : Image → Cpu → Instr → Option (List DataAccess)
  | .wrapper => localAccesses
  | .sign r => r.observes

inductive Form : Image → Instr → Prop where
  | scalar {i : Instr} : ScalarLeaf i → Form .wrapper i
  | select : Form .wrapper ⟨.cmov .e .q .rax (.reg .r12), 4⟩
  | branch (disp : Val) : Form .wrapper ⟨.call (.rel disp), 5⟩
  | child {r : Crypto.BlsFpSignBit.X86_64.StandardCall.Image} {i : Instr} :
      Crypto.BlsFpSignBit.X86_64.StandardCall.Form r i → Form (.sign r) i

private theorem Form.memory_effect (base : Val) {r : Image} {i : Instr} (kind : Form r i) (s : Cpu) (m : Mem)
    (data : List DataAccess) (live : s.ms = none) (observed : r.observes s i = some data)
    (reads : ReadsAgree data s.mem m) :
    ∃ effect : MemoryEffect, (∀ p, effect.touches p → ObservedByte data true p) ∧
      (step i s).mem = effect.apply s.mem ∧ step i {s with mem := m} = {step i s with mem := effect.apply m} := by
  cases kind with
  | scalar known => exact scalar_memory_effect i s m data known (scalar_accesses known ▸ observed) reads
  | select =>
    rw [cmove_effect _ live, cmove_effect _ (by exact live)]
    exact ⟨.none, fun _ h => h.elim, rfl, rfl⟩
  | branch displacement =>
    exact (Crypto.BlsFpCanonical.X86_64.StandardCall.LinkedForm.directCall displacement rfl).memory_effect s m data live observed reads
  | child original =>
    exact (Crypto.BlsFpSignBit.X86_64.StandardCall.family (signBase base)).memory_effect original s m data live observed reads

private theorem Form.platform (base : Val) {r : Image} {i : Instr} (kind : Form r i) (s : Cpu) (live : s.ms = none) :
    platformState (step i s) = platformState s := by
  cases kind with
  | scalar known => exact scalar_platform_frame _ s known
  | select => rw [cmove_effect _ live]; rfl
  | branch displacement => exact (Crypto.BlsFpCanonical.X86_64.StandardCall.LinkedForm.directCall displacement rfl).platform s live
  | child original => exact (Crypto.BlsFpSignBit.X86_64.StandardCall.family (signBase base)).platform original s live

def family (base : Val) : Family Image where
  bytes := Image.bytes
  address := Image.address base
  decoder := Image.decoder
  form := Form
  observes := Image.observes
  observes_overlay r s m i := by
    cases r with
    | wrapper => exact localAccesses_overlay s m i
    | sign r => exact (Crypto.BlsFpSignBit.X86_64.StandardCall.family (signBase base)).observes_overlay r s m i
  memory_effect := Form.memory_effect base
  platform := Form.platform base

def childAuthority (parent : Authority) (scope : BorrowScope) : Authority where
  readable p := parent.readable p ∧ scope.protected p
  writable p := parent.writable p ∧ scope.exclusive p
  executable p := parent.executable p ∧ scope.protected p

theorem child_scoped (parent : Authority) (scope : BorrowScope) : ScopedAuthority scope (childAuthority parent scope) :=
  ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => h.2⟩

private theorem parent_grants {parent : Authority} {scope : BorrowScope} {s : Cpu} {i : Instr} {data : List DataAccess}
    (g : PermittedAccesses (childAuthority parent scope) s i data) : PermittedAccesses parent s i data := by
  refine ⟨fun p h => ⟨(g.1 p h).1, (g.1 p h).2.1⟩, ?_⟩
  intro a seen p inside
  obtain ⟨address, rights⟩ := g.2 a seen p inside
  refine ⟨address, ?_⟩
  cases writing : a.write <;> simp only [writing, Bool.false_eq_true, if_false, if_true, childAuthority] at rights ⊢
  all_goals exact rights.1

theorem lift_sign {base : Val} {parent : Authority} {scope : BorrowScope} {s t : Cpu} {trace : List Event}
    (run : LinkedReplay (Crypto.BlsFpSignBit.X86_64.StandardCall.family (signBase base)) (childAuthority parent scope) s trace t) :
    LinkedReplay (family base) parent s trace t := by
  induction run with
  | nil => exact .nil _
  | @step s t r i events data live fetched form observed grants _ ih =>
    exact LinkedReplay.step (family := family base) (r := Image.sign r) live fetched
      (.child form) observed (parent_grants grants) ih

end Crypto.BlsFp2SignBit.X86_64.StandardCall
