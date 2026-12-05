import Proofs.BlsFpFromBytes64.X86Arguments
import Proofs.X86_64.LinkedExecution
import Proofs.KzgFrFromDigest.X86Linked

namespace Crypto.BlsFpFromBytes64.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (MemoryEffect ReadsAgree ObservedByte platformState)
open Crypto.X86_64.Linked (Family LinkedReplay)
open Crypto.BlsFpNeg.X86_64 (LocalForm localAccesses localAccesses_overlay local_memory_effect)

inductive Form : Image → Instr → Prop where
  | wrapper {i} : LocalForm i → Form .wrapper i
  | add {i} : Crypto.P256.ModAdd.X86_64.LocalForm i → Form .add i
  | mul {i} : Crypto.Kzg.FrMul.X86_64.LocalForm i → Form .mul i
  | call (disp : Val) : Form .wrapper ⟨.call (.rel disp), 5⟩

def observes : Image → Cpu → Instr → Option (List DataAccess)
  | .wrapper => localAccesses
  | .add => Crypto.P256.ModAdd.X86_64.dataAccesses
  | .mul => Crypto.Kzg.FrMul.X86_64.dataAccesses

private theorem overlay (i : Image) (s : Cpu) (m : Mem) (op : Instr) :
    observes i {s with mem := m} op = observes i s op := by
  cases i
  · exact localAccesses_overlay _ _ _
  · exact Crypto.Kzg.FrMul.X86_64.local_accesses_overlay _ _ _
  · rcases op with ⟨instruction, width⟩
    cases instruction <;> rfl

private theorem observed_effect {image : Image} {i : Instr} (form : Form image i) (s : Cpu)
    (other : Mem) (data : List DataAccess) (live : s.ms = none) (seen : observes image s i = some data)
    (reads : ReadsAgree data s.mem other) :
    ∃ effect : MemoryEffect, (∀ p, effect.touches p → ObservedByte data true p) ∧
      (step i s).mem = effect.apply s.mem ∧ step i {s with mem := other} = {step i s with mem := effect.apply other} := by
  cases form with
  | wrapper shape => exact local_memory_effect i s other data shape live seen reads
  | add shape => exact Crypto.P256.ModAdd.X86_64.local_memory_effect s other i data shape live seen reads
  | mul shape => exact Crypto.Kzg.FrMul.X86_64.memory_effect i s other data shape live seen reads
  | call disp =>
    by_cases canonicalTarget : canonical (s.rip + 5#64 + disp) = true
    · rw [step_call_rel (s := s) _ live canonicalTarget,
        step_call_rel (s := {s with mem := other}) _ live canonicalTarget]
      refine ⟨.write .q (s.regs.get .rsp - 8#64) (s.rip + 5#64), ?_, rfl, rfl⟩
      intro p hit
      change some [⟨true, s.regs.get .rsp - 8#64, 8⟩] = some data at seen
      obtain rfl := Option.some.inj seen
      exact ⟨_, List.mem_singleton_self _, rfl, hit⟩
    · refine ⟨.none, fun _ h => h.elim, ?_, ?_⟩ <;>
        simp [step, Cpu.stopped, live, Cpu.halt, canonicalTarget, MemoryEffect.apply]

private theorem keeps_platform {image : Image} {i : Instr} (form : Form image i) (s : Cpu)
    (live : s.ms = none) : platformState (step i s) = platformState s := by
  cases form with
  | wrapper localForm => exact localForm.platform s live
  | add localForm =>
    cases localForm with
    | scalar attached => exact Crypto.X86_64.scalar_platform_frame i s attached
    | selectRegister condition dst source width shape =>
      subst i
      simp [step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, Cpu.setReg, Cpu.setRip, platformState]
    | select condition dst source width unlocked shape =>
      subst i
      simp [step, Cpu.stopped, live, Op.lockIllegal, unlocked, Cpu.setReg, Cpu.setRip, platformState]
  | mul mulForm => exact mulForm.platform live
  | call disp =>
    by_cases target : canonical (s.rip + 5#64 + disp) = true
    · rw [step_call_rel _ live target]
      rfl
    · simp [step, Cpu.stopped, live, Cpu.halt, target, platformState]

def family (base : Val) : Family Image where
  bytes := Image.bytes
  address := Image.address base
  decoder := Image.decoder
  form := Form
  observes := observes
  observes_overlay := overlay
  memory_effect form s m data live seen reads := observed_effect form s m data live seen reads
  platform := keeps_platform

theorem wrapper_family {base : Val} {a : Authority} {s t : Cpu} {ops : List Instr}
    {events : List Crypto.X86_64.Event}
    (run : Crypto.X86_64.FieldReplay.Replay Image.wrapper.decoder Image.wrapper.bytes base a s ops events t) :
    LinkedReplay (family base) a s events t := by
  induction run with
  | nil => exact .nil _
  | step live fetched form seen grants _ ih =>
    exact .step (family := family base) (r := Image.wrapper) live fetched (.wrapper form) seen grants ih

theorem mul_family {base : Val} {a : Authority} {s t : Cpu} {ops : List Instr}
    {events : List Crypto.X86_64.Event}
    (run : BlsFpMul.X86_64.Replay (Image.mul.address base) a s ops events t) :
    LinkedReplay (family base) a s events t := by
  induction run with
  | nil => exact .nil _
  | step live fetched form seen grants _ ih =>
    exact .step (family := family base) (r := Image.mul) live fetched (.mul form) seen grants ih

theorem add_family {base : Val} {a : Authority} {s t : Cpu} {ops : List Instr}
    {events : List Crypto.X86_64.Event}
    (run : Crypto.P256.ModAdd.X86_64.Replay Image.add.bytes (Image.add.address base) a s ops events t) :
    LinkedReplay (family base) a s events t := by
  induction run with
  | nil => exact .nil _
  | step live fetched form seen grants _ ih =>
    exact .step (family := family base) (r := Image.add) live fetched (.add form) seen grants ih

end Crypto.BlsFpFromBytes64.X86_64
