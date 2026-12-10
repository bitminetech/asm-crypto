import Proofs.BlsG1Uncompress.X86HalfwordReplay
import Proofs.BlsFpCanonical.X86Linked
import Proofs.X86_64.LinkedExecution

namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (MemoryEffect ReadsAgree ObservedByte platformState)
open Crypto.X86_64.Linked (Family)
open Crypto.BlsFpNeg.X86_64 (LocalForm localAccesses localAccesses_overlay local_memory_effect)

inductive WrapperForm : Unit → Instr → Prop where
  | localInstruction {i : Instr} (form : LocalForm i) : WrapperForm () i
  | halfword : WrapperForm () scanHalfword
  | call (displacement : Val) : WrapperForm () ⟨.call (.rel displacement), 5⟩

private theorem WrapperForm.memory {r : Unit} {i : Instr} (form : WrapperForm r i)
    (s : Cpu) (m : Mem) (data : List DataAccess) (live : s.ms = none)
    (observed : localAccesses s i = some data) (reads : ReadsAgree data s.mem m) :
    ∃ effect : MemoryEffect, (∀ p, effect.touches p → ObservedByte data true p) ∧
      (step i s).mem = effect.apply s.mem ∧ step i {s with mem := m} = {step i s with mem := effect.apply m} := by
  cases form with
  | localInstruction form => exact local_memory_effect i s m data form live observed reads
  | halfword =>
    rw [halfword_observation] at observed
    obtain rfl := Option.some.inj observed
    exact halfword_overlay s m live reads
  | call d =>
    exact (Crypto.BlsFpCanonical.X86_64.LinkedForm.directCall d rfl).memory_effect s m data live observed reads

private theorem WrapperForm.platform {r : Unit} {i : Instr} (form : WrapperForm r i)
    (s : Cpu) (live : s.ms = none) : platformState (step i s) = platformState s := by
  cases form with
  | localInstruction form => exact form.platform s live
  | halfword => exact halfword_platform s live
  | call d => exact (Crypto.BlsFpCanonical.X86_64.LinkedForm.directCall d rfl).platform s live

def wrapperFamily (base : Val) : Family Unit where
  bytes := fun _ => x86Instructions
  address := fun _ => base
  decoder := fun _ => decodeChunk
  form := WrapperForm
  observes := fun _ => localAccesses
  observes_overlay _ s m i := localAccesses_overlay s m i
  memory_effect := WrapperForm.memory
  platform := WrapperForm.platform

end Crypto.BlsG1Uncompress.X86_64
