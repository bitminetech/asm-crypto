import Proofs.X25519.X86InverseCall
import Proofs.X25519Invert.X86Linked
import Proofs.Poly1305.X86BlocksPath
import Proofs.X86_64.PlatformFrame

namespace Crypto.X25519.Ladder.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event Environment MemoryEffect ObservedByte ReadsAgree ReportedAccess platformState scalar_platform_frame)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses ScopedAuthority authorized_event)
open Crypto.Poly1305.X86_64 (LocalForm localAccesses localAccesses_overlay local_memory_effect)

inductive Fetched (base : Val) (s : Cpu) (i : Instr) : Prop where
  | main (found : fetch base s = some i)
  | inverse (found : Crypto.X25519.Invert.X86_64.fetch (inverseBase base) s = some i)
  | add (found : Crypto.X25519.Add.X86_64.fetch (WorkImage (.add .a .x2 .z2))
      (workAddress base (.add .a .x2 .z2)) s = some i)
  | sub (found : Crypto.X25519.Add.X86_64.fetch (WorkImage (.sub .b .x2 .z2))
      (workAddress base (.sub .b .x2 .z2)) s = some i)
  | scale (found : Crypto.Poly1305.X86_64.fetch (WorkImage (.scale .temp .e))
      (workAddress base (.scale .temp .e)) s = some i)
  | mul (found : Crypto.Poly1305.X86_64.fetch (WorkImage (.mul .temp .x2 .temp))
      (workAddress base (.mul .temp .x2 .temp)) s = some i)
  | swap (found : Crypto.Poly1305.X86_64.fetch Crypto.X25519Cswap.X86_64.instructions
      (swapAddress base) s = some i)

/-- Exact linked fetch witnesses transport over changes to unborrowed bytes. -/
def LinkedFetch (base : Val) (scope : BorrowScope) (s : Cpu) (i : Instr) : Prop :=
  ∀ m, KeepsBorrowed scope s.mem.read m.read → Fetched base {s with mem := m} i

/-- The same instruction produces the same register/control effect on any
overlay that agrees on the instruction's reported reads. -/
def SafeEffect (s : Cpu) (i : Instr) (data : List DataAccess) : Prop :=
  platformState (step i s) = platformState s ∧
  ∀ m, ReadsAgree data s.mem m →
    ∃ effect : MemoryEffect, (∀ p, effect.touches p → ObservedByte data true p) ∧
      (step i s).mem = effect.apply s.mem ∧
      step i {s with mem := m} = {step i s with mem := effect.apply m}

theorem local_platform (s : Cpu) (i : Instr) (form : LocalForm i) (live : s.ms = none) :
    platformState (step i s) = platformState s := by
  cases form with
  | scalar known => exact scalar_platform_frame i s known
  | conditional d r n h | multiply r n h =>
    subst i
    simp (config := {decide := true}) [step, Cpu.stopped, live, Op.lockIllegal, Cpu.getReg, Cpu.readOperand,
      Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Cpu.setMdPair, Flags.mulFlags, platformState]
  | multiplyMemory ea len unlocked same =>
    subst i
    change platformState (step (Crypto.X86_64.mulOperand (.mem ea) len) s) = platformState s
    rw [Crypto.X86_64.step_multiply_memory s ea len live unlocked]
    rfl
  | multiplyLow d r imm n h =>
    subst i
    cases imm <;>
      simp (config := {decide := true}) [step, Cpu.stopped, live, Op.lockIllegal, Cpu.getReg, Cpu.readOperand,
        Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, imulrEncodable, Flags.mulFlags, platformState]

theorem local_effect {s : Cpu} {i : Instr} {data : List DataAccess}
    (form : LocalForm i) (live : s.ms = none) (seen : localAccesses s i = some data) :
    SafeEffect s i data :=
  ⟨local_platform s i form live, fun m same => local_memory_effect i s m data form live seen same⟩

theorem direct_effect (s : Cpu) (disp : Val) (live : s.ms = none)
    (target : canonical (s.rip + 5#64 + disp) = true) :
    SafeEffect s ⟨.call (.rel disp), 5⟩ [⟨true, s.regs.get .rsp - 8#64, 8⟩] := by
  refine ⟨?_, ?_⟩
  · rw [step_call_rel _ live target]
    rfl
  intro m _
  rw [step_call_rel _ live target, step_call_rel (s := {s with mem := m}) _ live target]
  exact ⟨.write .q (s.regs.get .rsp - 8#64) (s.rip + 5#64),
    fun _ hit => ⟨_, List.mem_singleton_self _, rfl, hit⟩, rfl, rfl⟩

def siteAccesses (s : Cpu) (i : Instr) : Option (List DataAccess) :=
  (localAccesses s i).orElse fun _ =>
    match i.op with
    | .bit .btr .q (.reg _ false) (.imm _) | .bit .bts .q (.reg _ false) (.imm _) => some []
    | _ => none

theorem observed_site {s : Cpu} {i : Instr} {data : List DataAccess}
    (seen : localAccesses s i = some data) : siteAccesses s i = some data := by
  simp only [siteAccesses, seen, Option.orElse_some]

theorem site_overlay (s : Cpu) (m : Mem) (i : Instr) :
    siteAccesses {s with mem := m} i = siteAccesses s i := by
  rw [siteAccesses, siteAccesses, localAccesses_overlay]

structure LinkedStep (base : Val) (scope : BorrowScope) (rights : Authority) (s : Cpu) (i : Instr) (data : List DataAccess) :
    Prop where
  live : s.ms = none
  fetch : LinkedFetch base scope s i
  observed : siteAccesses s i = some data
  grants : PermittedAccesses rights s i data
  overlay : SafeEffect s i data

inductive NativeReplay (base : Val) (scope : BorrowScope) (rights : Authority) : Cpu → List Event → Cpu → Prop where
  | nil (s : Cpu) : NativeReplay base scope rights s [] s
  | cons {s out : Cpu} {i : Instr} {data : List DataAccess} {tail : List Event}
      (here : LinkedStep base scope rights s i data) (later : NativeReplay base scope rights (step i s) tail out) :
      NativeReplay base scope rights s ((s.rip, i, data) :: tail) out

theorem NativeReplay.platform {base : Val} {scope : BorrowScope} {rights : Authority}
    {s t : Cpu} {events : List Event} (path : NativeReplay base scope rights s events t) :
    platformState t = platformState s := by
  induction path with
  | nil => rfl
  | cons head _ rest => exact rest.trans head.overlay.1

theorem NativeReplay.borrowed {base : Val} {scope : BorrowScope} {a : Authority} {s out : Cpu}
    {events : List Event} (run : NativeReplay base scope a s events out) (rights : ScopedAuthority scope a) :
    ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  induction run with
  | nil => simp
  | cons head _ rest =>
    intro e seen
    rcases List.mem_cons.mp seen with rfl | tail
    · exact authorized_event rights (fun p h => (head.grants.1 p h).2)
        (fun access hit p h => (head.grants.2 access hit p h).2)
    · exact rest e tail


inductive Schedule (base : Val) {scope : BorrowScope} (rights : Authority) (env : Environment scope) :
    Nat → Cpu → List Event → Cpu → Prop where
  | nil (tick : Nat) (s : Cpu) : Schedule base rights env tick s [] s
  | cons {s out : Cpu} {i : Instr} {data : List DataAccess} {tail : List Event} {tick : Nat}
      (live : s.ms = none) (found : LinkedFetch base scope {s with mem := env.memory tick s} i)
      (reported : siteAccesses s i = some data) (permitted : PermittedAccesses rights s i data)
      (later : Schedule base rights env (tick + 1) (step i {s with mem := env.memory tick s}) tail out) :
      Schedule base rights env tick s ((s.rip, i, data) :: tail) out

theorem NativeReplay.schedule {base : Val} {scope : BorrowScope} {a : Authority} {s out : Cpu} {events : List Event}
    (native : NativeReplay base scope a s events out) (rights : ScopedAuthority scope a) (env : Environment scope)
    (tick : Nat) (m : Mem) (held : KeepsBorrowed scope s.mem.read m.read) :
    ∃ memory, Schedule base a env tick {s with mem := m} events {out with mem := memory} ∧
      KeepsBorrowed scope out.mem.read memory.read := by
  induction native generalizing tick m with
  | nil => exact ⟨m, .nil _ _, held⟩
  | @cons s out i data tail here later ih =>
    let current : Cpu := {s with mem := m}
    let incoming := env.memory tick current
    have before := held.trans (env.keeps tick current)
    have entitled : CallAccess scope (ReportedAccess s.rip i data) :=
      authorized_event (event := (s.rip, i, data)) rights (fun p h => (here.grants.1 p h).2)
        (fun a location p h => (here.grants.2 a location p h).2)
    have read : ReadsAgree data s.mem incoming := fun p hp => before _ (entitled.1 p (.inr hp))
    obtain ⟨effect, _, memory, stepState⟩ := here.overlay.2 incoming read
    have after : KeepsBorrowed scope (step i s).mem.read (effect.apply incoming).read := by
      rw [memory]
      exact effect.keeps before
    obtain ⟨final, replay, preserved⟩ := ih (tick + 1) _ after
    have decoder : LinkedFetch base scope {current with mem := incoming} i :=
      fun m agree => here.fetch m (before.trans agree)
    have observed : siteAccesses current i = some data := by rw [site_overlay, here.observed]
    refine ⟨final, .cons here.live decoder observed here.grants ?_, preserved⟩
    change Schedule base a env (tick + 1) (step i {s with mem := incoming}) tail {out with mem := final}
    rw [stepState]
    exact replay

end Crypto.X25519.Ladder.X86_64
