import Proofs.BlsFpMul.X86ADXReplay
import Proofs.BlsFp2MulFpStandard.X86Branch
import Proofs.X86_64.LinkedExecution

namespace Crypto.BlsFp2MulFpStandard.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (MemoryEffect ReadsAgree ObservedByte platformState)
open Crypto.X86_64.Linked (Family LinkedReplay)
open Crypto.P256.ModAdd.X86_64 (LocalForm dataAccesses)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp2Add.X86_64 (args)

inductive ImageId where
  | wrapper
  | mul
  | adx

def imageBytes (sha : Bool) : ImageId → List (Array UInt8)
  | .wrapper => bytes sha
  | .mul => if sha then [] else Crypto.BlsFpMul.Standard.x86Instructions
  | .adx => if sha then Crypto.BlsFpMul.Standard.x86ADXInstructions else []

def imageAddress (sha : Bool) (base : Val) : ImageId → Val
  | .wrapper => base
  | .mul | .adx => childBase sha base

def imageDecoder : ImageId → Array UInt8 → Option Instr
  | .wrapper => Crypto.P256.ModAdd.X86_64.decodeChunk
  | .mul => Crypto.Kzg.FrMul.X86_64.decodeChunk
  | .adx => Crypto.BlsFpMul.X86_64.ADX.decodeChunk

inductive Form : ImageId → Instr → Prop where
  | wrapper {i} : LocalForm i → Form .wrapper i
  | mul {i} : Crypto.Kzg.FrMul.X86_64.LocalForm i → Form .mul i
  | adx {i} : Crypto.BlsFpMul.X86_64.ADX.LocalForm i → Form .adx i
  | call (disp : Val) : Form .wrapper ⟨.call (.rel disp), 5⟩

def observes (image : ImageId) (s : Cpu) (i : Instr) : Option (List DataAccess) :=
  match image, i.op with
  | .wrapper, .call (.rel _) => some [⟨true, s.regs.get .rsp - 8#64, 8⟩]
  | .mul, _ => Crypto.Kzg.FrMul.X86_64.dataAccesses s i
  | .adx, _ => Crypto.BlsFpMul.X86_64.ADX.dataAccesses s i
  | _, _ => dataAccesses s i

private theorem wrapperObserve {i : Instr} (known : LocalForm i) (s : Cpu) :
    observes .wrapper s i = dataAccesses s i := by
  cases known with
  | select _ _ _ _ _ exactOp => subst i; rfl
  | selectRegister _ _ _ _ exactOp => subst i; rfl
  | scalar scalarOp =>
    obtain ⟨op, width⟩ := i
    obtain ⟨form, shape⟩ := scalarOp
    change op = form.op at shape
    subst op
    cases form <;> rfl

private theorem overlay (i : ImageId) (s : Cpu) (m : Mem) (op : Instr) :
    observes i {s with mem := m} op = observes i s op := by
  cases i
  case mul => exact Crypto.Kzg.FrMul.X86_64.local_accesses_overlay s m op
  case adx => exact Crypto.BlsFpMul.X86_64.ADX.local_accesses_overlay s m op
  case wrapper =>
    rcases op with ⟨instruction, width⟩ <;>
    cases instruction <;> try rfl

private theorem observed_effect  {image : ImageId} {i : Instr} (form : Form image i) (s : Cpu)
    (other : Mem) (data : List DataAccess) (live : s.ms = none) (seen : observes image s i = some data)
    (reads : ReadsAgree data s.mem other) :
    ∃ effect : MemoryEffect, (∀ p, effect.touches p → ObservedByte data true p) ∧
      (step i s).mem = effect.apply s.mem ∧ step i {s with mem := other} = {step i s with mem := effect.apply other} := by
  cases form with
  | wrapper shape => exact Crypto.P256.ModAdd.X86_64.local_memory_effect s other i data shape live ((wrapperObserve shape s).symm ▸ seen) reads
  | mul shape => exact Crypto.Kzg.FrMul.X86_64.memory_effect i s other data shape live seen reads
  | adx shape => exact Crypto.BlsFpMul.X86_64.ADX.memory_effect i s other data shape live seen reads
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

private theorem keeps_platform  {image : ImageId} {i : Instr} (form : Form image i) (s : Cpu)
    (live : s.ms = none) : platformState (step i s) = platformState s := by
  cases form with
  | mul localForm => exact localForm.platform live
  | adx localForm => exact localForm.platform live
  | wrapper localForm =>
    cases localForm with
    | scalar attached => exact Crypto.X86_64.scalar_platform_frame i s attached
    | selectRegister condition dst source width shape =>
      subst i
      simp [step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, Cpu.setReg, Cpu.setRip, platformState]
    | select condition dst source width unlocked shape =>
      subst i
      simp [step, Cpu.stopped, live, Op.lockIllegal, unlocked, Cpu.setReg, Cpu.setRip, platformState]
  | call disp =>
    by_cases target : canonical (s.rip + 5#64 + disp) = true
    · rw [step_call_rel _ live target]
      rfl
    · simp [step, Cpu.stopped, live, Cpu.halt, target, platformState]


def family (sha : Bool) (base : Val) : Family ImageId where
  bytes := fun i => imageBytes sha i
  address := imageAddress sha base
  decoder := imageDecoder
  form := Form
  observes := observes
  observes_overlay := overlay
  memory_effect form s m data live seen reads := observed_effect form s m data live seen reads
  platform := keeps_platform

theorem wrapper_family {sha : Bool} {base : Val} {a : Authority} {s t : Cpu} {ops : List Instr}
    {events : List Crypto.X86_64.Event}
    (run : Crypto.P256.ModAdd.X86_64.Replay (imageBytes sha .wrapper) base a s ops events t) :
    LinkedReplay (family sha base) a s events t := by
  induction run with
  | nil => exact .nil _
  | step live fetched form seen grants _ ih =>
    have reported := (wrapperObserve form _).trans seen
    exact .step (family := family sha base) (r := ImageId.wrapper) live fetched (.wrapper form) reported grants ih

theorem mul_family {base : Val} {a : Authority} {s t : Cpu} {ops : List Instr}
    {events : List Crypto.X86_64.Event}
    (run : Crypto.BlsFpMul.X86_64.StandardCall.Replay (imageAddress false base .mul) a s ops events t) :
    LinkedReplay (family false base) a s events t := by
  induction run with
  | nil => exact .nil _
  | step live fetched form seen grants _ ih =>
    exact .step (family := family false base) (r := ImageId.mul) live fetched (.mul form) seen grants ih

theorem adx_family {base : Val} {a : Authority} {s t : Cpu} {ops : List Instr}
    {events : List Crypto.X86_64.Event}
    (run : Crypto.BlsFpMul.X86_64.ADX.Replay (imageAddress true base .adx) a s ops events t) :
    LinkedReplay (family true base) a s events t := by
  induction run with
  | nil => exact .nil _
  | step live fetched form seen grants _ ih =>
    exact .step (family := family true base) (r := ImageId.adx) live fetched (.adx form) seen grants ih

open Crypto.P256.ModAdd.X86_64 (checkFragment DataGrants Replay fragment_replay decodeAt loaded fetch_loaded)

theorem fragments (sha : Bool) :
    checkFragment (bytes sha) 0 enter = true ∧
      checkFragment (bytes sha) 18 upperArgs = true ∧
      checkFragment (bytes sha) 36 leave = true ∧
      (∀ hi, decodeAt (bytes sha) (callOffset hi) = some (branch sha (callOffset hi))) := by
  cases sha <;> decide +kernel

theorem wrapper_segment {sha : Bool} {base : Val} {s : Cpu} {a : Authority}
    {off : Nat} {ops : List Instr} (check : checkFragment (bytes sha) off ops = true)
    (here : s.rip = base + BitVec.ofNat 64 off) (image : loaded (bytes sha) base s)
    (code : CodeAuthority (bytes sha) base a) (grants : DataGrants a ops s)
    (live : (execute ops s).ms = none) :
    ∃ trace, Replay (bytes sha) base a s ops trace (execute ops s) ∧
      LinkedReplay (family sha base) a s trace (execute ops s) := by
  obtain ⟨trace, actual⟩ := fragment_replay check here image code grants live
  exact ⟨trace, actual, wrapper_family actual⟩

def callEvent (sha hi : Bool) (s : Cpu) : Crypto.X86_64.Event :=
  (s.rip, branch sha (callOffset hi), [⟨true, s.regs.get .rsp - 8#64, 8⟩])

theorem call_segment {sha : Bool} {base : Val} {s : Cpu} {a : Authority}
    (hi : Bool) (here : s.rip = base + BitVec.ofNat 64 (callOffset hi))
    (image : loaded (bytes sha) base s) (live : s.ms = none) (safe : canonical (childBase sha base) = true)
    (grants : PermittedAccesses a s (branch sha (callOffset hi)) (callEvent sha hi s).2.2) :
    LinkedReplay (family sha base) a s [callEvent sha hi s] (invoked sha base hi s) := by
  have fits : callOffset hi < 2^64 := by cases hi <;> decide
  have seen := fetch_loaded image here fits ((fragments sha).2.2.2 hi)
  rw [← branch_effect sha base hi s live here safe]
  exact .step (r := ImageId.wrapper) live seen (.call _) rfl grants (.nil _)

end Crypto.BlsFp2MulFpStandard.X86_64
