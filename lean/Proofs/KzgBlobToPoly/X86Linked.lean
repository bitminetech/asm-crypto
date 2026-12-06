import Proofs.KzgBlobToPoly.X86Code
import Proofs.KzgFrFromBytes.X86Equal
import Proofs.X86_64.LinkedExecution

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event MemoryEffect ObservedByte ReadsAgree platformState)
open Crypto.X86_64.Linked (Family LinkedReplay)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.BlsFpNeg.X86_64 (LocalForm localAccesses localAccesses_overlay local_memory_effect)

namespace Child
export Crypto.Kzg.FrFromBytes.X86_64 (LinkedForm)
end Child

inductive Image where
  | wrapper
  | child (which : Crypto.Kzg.FrFromBytes.X86_64.Image)

def Image.bytes : Image → List (Array UInt8)
  | .wrapper => x86Instructions
  | .child which => which.bytes

def Image.address (base : Val) : Image → Val
  | .wrapper => base
  | .child which => which.address (parserBase base)

def Image.decoder : Image → Array UInt8 → Option Instr
  | .wrapper => decodeChunk
  | .child which => which.decoder

inductive Form : Image → Instr → Prop where
  | wrapper {op : Instr} (form : LocalForm op) : Form .wrapper op
  | child {which : Crypto.Kzg.FrFromBytes.X86_64.Image} {op : Instr}
      (form : Child.LinkedForm which op) : Form (.child which) op
  | directCall (disp : Val) : Form .wrapper ⟨.call (.rel disp), 5⟩
  | scale : Form .wrapper scaleIndex

noncomputable def Image.observes (r : Image) (s : Cpu) (op : Instr) : Option (List DataAccess) :=
  match r with
  | .wrapper => @ite _ (op = scaleIndex) (Classical.propDecidable _) (some []) (localAccesses s op)
  | .child which => which.observes s op

private theorem Image.observes_overlay (r : Image) (s : Cpu) (m : Mem) (i : Instr) :
    r.observes {s with mem := m} i = r.observes s i := by
  cases r
  · by_cases scaled : i = scaleIndex
    all_goals simp [Image.observes, scaled, localAccesses_overlay]
  · exact Crypto.Kzg.FrFromBytes.X86_64.Image.observes_overlay _ _ _ _

private theorem scale_overlay (s : Cpu) (other : Mem) (live : s.ms = none) :
    (step scaleIndex s).mem = s.mem ∧
      step scaleIndex {s with mem := other} = {step scaleIndex s with mem := other} := by
  simp (config := {decide := true}) [scaleIndex, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Value.writeView]

private theorem call_memory (s : Cpu) (other : Mem) (disp : Val)
    (live : s.ms = none) (data : List DataAccess)
    (observed : [⟨true, s.regs.get .rsp - 8#64, 8⟩] = data) :
    let op : Instr := ⟨.call (.rel disp), 5⟩
    ∃ effect : MemoryEffect, (∀ p, effect.touches p → ObservedByte data true p) ∧
      (step op s).mem = effect.apply s.mem ∧
      step op {s with mem := other} = {step op s with mem := effect.apply other} := by
  dsimp only
  subst data
  by_cases target : canonical (s.rip + 5#64 + disp) = true
  · rw [step_call_rel (s := s) _ live target, step_call_rel (s := {s with mem := other}) _ live target]
    exact ⟨.write .q (s.regs.get .rsp - 8#64) (s.rip + 5#64),
      fun _ hit => ⟨_, List.mem_singleton_self _, rfl, hit⟩, rfl, rfl⟩
  · refine ⟨.none, fun _ h => h.elim, ?_, ?_⟩ <;>
      simp [X86.step, Cpu.stopped, live, Cpu.halt, target, MemoryEffect.apply]

private theorem Form.memory_effect {r : Image} {i : Instr} (form : Form r i) (s : Cpu) (other : Mem)
    (data : List DataAccess) (live : s.ms = none) (observed : r.observes s i = some data)
    (reads : ReadsAgree data s.mem other) :
    ∃ effect : MemoryEffect, (∀ p, effect.touches p → ObservedByte data true p) ∧
      (step i s).mem = effect.apply s.mem ∧
      step i {s with mem := other} = {step i s with mem := effect.apply other} := by
  cases form with
  | wrapper kind =>
    by_cases scaled : i = scaleIndex
    · subst i
      have eq := scale_overlay s other live
      exact ⟨.none, fun _ hit => hit.elim, eq.1, eq.2⟩
    · exact local_memory_effect i s other data kind live (by simpa [Image.observes, scaled] using observed) reads
  | child kind =>
    cases kind with
    | wrapper localKind => exact local_memory_effect i s other data localKind live observed reads
    | multiply localKind => exact Crypto.Kzg.FrMul.X86_64.memory_effect i s other data localKind live observed reads
    | directCall disp shape =>
      subst i
      exact call_memory s other disp live data (Option.some.inj observed)
  | directCall disp =>
    have distinct : (⟨.call (.rel disp), 5⟩ : Instr) ≠ scaleIndex := by
      intro eq
      cases eq
    rw [Image.observes, if_neg distinct] at observed
    exact call_memory s other disp live data (Option.some.inj observed)
  | scale =>
    have eq := scale_overlay s other live
    exact ⟨.none, fun _ hit => hit.elim, eq.1, eq.2⟩

private theorem call_platform (s : Cpu) (disp : Val) (live : s.ms = none) :
    platformState (step ⟨.call (.rel disp), 5⟩ s) = platformState s := by
  by_cases target : canonical (s.rip + 5#64 + disp) = true
  · rw [step_call_rel (s := s) _ live target]
    rfl
  · simp [X86.step, Cpu.stopped, live, Cpu.halt, target, platformState]

private theorem Form.platform {r : Image} {i : Instr} (form : Form r i) (s : Cpu) (live : s.ms = none) :
    platformState (step i s) = platformState s := by
  cases form with
  | wrapper kind => exact kind.platform s live
  | child kind =>
    cases kind with
    | wrapper localKind => exact localKind.platform s live
    | multiply localKind => exact localKind.platform live
    | directCall disp shape => subst i; exact call_platform s disp live
  | directCall disp => exact call_platform s disp live
  | scale =>
    simp (config := {decide := true}) [scaleIndex, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand,
      Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      Value.writeView, platformState]
    unfold Flags.shiftFlags
    repeat' split <;> rfl

noncomputable def family (base : Val) : Family Image where
  bytes := Image.bytes
  address := Image.address base
  decoder := Image.decoder
  form := Form
  observes := Image.observes
  observes_overlay := Image.observes_overlay
  memory_effect := fun kind s m data live obs agree => kind.memory_effect s m data live obs agree
  platform := fun kind s live => kind.platform s live

def narrowed (scope : BorrowScope) (auth : Authority) : Authority where
  readable p := auth.readable p ∧ scope.protected p
  writable p := auth.writable p ∧ scope.exclusive p
  executable p := auth.executable p ∧ scope.protected p

theorem lift_parser {base : Val} {s out : Cpu} {events : List Event}
    (auth : Authority) (region : BorrowScope)
    (ran : Crypto.Kzg.FrFromBytes.X86_64.LinkedReplay (parserBase base) (narrowed region auth) s events out) :
    LinkedReplay (family base) auth s events out := by
  induction ran with
  | nil => exact .nil _
  | @step s t which i events data live fetched form observed granted later ih =>
    have body : PermittedAccesses auth s i data := by
      refine ⟨?_, ?_⟩
      · intro p hit
        exact ⟨(granted.1 p hit).1, (granted.1 p hit).2.1⟩
      · intro a used p hit
        have checked := granted.2 a used p hit
        refine ⟨checked.1, ?_⟩
        cases written : a.write
        all_goals
          simp only [written, Bool.false_eq_true, if_false, if_true, narrowed] at checked ⊢
          exact checked.2.1
    exact .step (r := Image.child which) live fetched (.child form) observed body ih

end Crypto.Kzg.BlobToPoly.X86_64
