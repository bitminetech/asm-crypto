import Proofs.Ed25519PublicKey.X86QualifiedSchedule
import Proofs.SHA512Block.X86SeedCopyPublicTrace

namespace Crypto.Ed25519.PublicKey.X86_64.Qualified

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment ReportedAccess ReadsAgree)
open Crypto.X86_64.FieldReplay (fetch fetch_loaded loaded decodeAt)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses ScopedAuthority authorized_event)
open Crypto.SHA512Block.X86_64 (MachineSeedAccess SeedCallPlacement seedCall seedCallAccess)
open Crypto.Keccak256 (byteLength)

inductive CallerReplay (base : Val) (authority : Authority) : Cpu → List Event → Cpu → Prop where
  | nil (s : Cpu) : CallerReplay base authority s [] s
  | step {s out i data events}
      (loaded : fetch decode entryImage base s = some i) (form : ExecutableForm s i data)
      (allowed : PermittedAccesses authority s i data)
      (tail : CallerReplay base authority (X86.step i s) events out) :
      CallerReplay base authority s ((s.rip, i, data) :: events) out

theorem CallerReplay.append {base authority s next out first last}
    (front : CallerReplay base authority s first next) (tail : CallerReplay base authority next last out) :
    CallerReplay base authority s (first ++ last) out := by
  induction front with
  | nil => exact tail
  | step loaded form allowed _ ih => exact .step loaded form allowed (ih tail)

theorem CallerReplay.scalar {base authority s code events out}
    (path : Crypto.SHA512Block.X86_64.MachineSeedReplay decode entryImage base authority s code events out) :
    CallerReplay base authority s events out := by
  induction path with
  | nil => exact .nil _
  | step live loaded form observes allowed _ ih => exact .step loaded (.expand (.scalar live form observes)) allowed ih

theorem CallerReplay.call {base authority s off disp}
    (ready : SeedCallPlacement entryImage base authority s off disp)
    (fits : off < 2 ^ 64) (decoded : decodeAt decode entryImage off = some (seedCall disp)) :
    CallerReplay base authority s [(s.rip, seedCall disp, seedCallAccess s)] (X86.step (seedCall disp) s) := by
  have view := Crypto.SHA512Block.X86_64.machineSeedCall_replays decode entryImage base authority s off disp fits decoded ready
  exact .step view.fetched (.expand (.direct disp view.live)) view.grant (.nil _)

theorem CallerReplay.expandNop {base authority s} (pc : s.rip = base + 20#64)
    (code : loaded entryImage base s) (running : s.ms = none)
    (allowed : PermittedAccesses authority s nop []) :
    CallerReplay base authority s [(s.rip, nop, [])] {s with rip := s.rip + 3#64} := by
  have decoded := fetch_loaded (decoder := decode) (off := 20) code pc (by decide)
    (by decide +kernel : decodeAt decode entryImage 20 = some nop)
  have native := CallerReplay.step decoded (.wrapperNop running) allowed (.nil _)
  rw [wrapperNop_step _ running] at native
  exact native

theorem CallerReplay.schedule {profile base authority s out events sc}
    (path : CallerReplay base authority s events out) (rights : ScopedAuthority sc authority)
    (code : ∀ j < byteLength entryImage, sc.protected (base + BitVec.ofNat 64 j))
    (env : Environment sc) (tick : Nat) (mem : Mem) (kept : KeepsBorrowed sc s.mem.read mem.read) :
    ∃ finalMem, Scheduled profile base authority env tick {s with mem := mem} events {out with mem := finalMem} ∧
      KeepsBorrowed sc out.mem.read finalMem.read := by
  induction path generalizing tick mem with
  | nil => exact ⟨mem, .nil _ _, kept⟩
  | @step s out i data events loaded form allowed rest ih =>
    let current : Cpu := {s with mem := mem}
    let ambient := env.memory tick current
    have before := kept.trans (env.keeps tick current)
    have owned : CallAccess sc (ReportedAccess s.rip i data) :=
      authorized_event (event := (s.rip, i, data)) rights (fun p h => (allowed.1 p h).2)
        (fun a seen p h => (allowed.2 a seen p h).2)
    have reads : ReadsAgree data s.mem ambient := fun p hit => before p (owned.1 p (.inr hit))
    obtain ⟨effect, _, serial, actual⟩ := form.memory ambient reads
    have after : KeepsBorrowed sc (X86.step i s).mem.read (effect.apply ambient).read := by
      rw [serial]
      exact effect.keeps before
    obtain ⟨final, run, retained⟩ := ih (tick + 1) _ after
    have decoded := (Crypto.X86_64.FieldReplay.fetch_agrees before code).trans loaded
    refine ⟨final, .step (.caller decoded) (form.overlay ambient) allowed owned ?_, retained⟩
    change Scheduled profile base authority env (tick + 1) (X86.step i {s with mem := ambient}) events
      {out with mem := final}
    rw [actual]
    exact run

open Crypto.Poly1305.X86_64 (callerStack entered_caller_state caller_enter_execution)
open Crypto.HMACSHA256.X86_64 (direct_call pushedMemory)
open Crypto.SHA512Block.X86_64 (MachineSeedCallView)
open Crypto.ChaCha20.X86_64 (execute)

def savedCaller (s : Cpu) := execute save s

theorem saved_caller_effect (s : Cpu) (live : s.ms = none) :
    (savedCaller s).ms = none ∧ (savedCaller s).rip = s.rip + 17#64 ∧
      (savedCaller s).regs = s.regs.set .rsp (s.regs.get .rsp - 248#64) ∧
      (savedCaller s).mem = pushedMemory s 6 := by
  have effect : savedCaller s = Crypto.Poly1305.X86_64.enteredCaller s 200#64 7 :=
    caller_enter_execution s 200#64 7 live
  rw [effect]
  obtain ⟨running, pointer, regs, cells⟩ := entered_caller_state s 200#64 7
  have stack : callerStack s 200#64 = s.regs.get .rsp - 248#64 := by
    unfold callerStack
    rw [BitVec.sub_sub]
    rfl
  exact ⟨running.trans live, pointer, regs.trans (congrArg (s.regs.set .rsp) stack), cells⟩

private theorem call_regs (s : Cpu) (disp : Val) (live : s.ms = none)
    (target : canonical (s.rip + 5#64 + disp) = true) (r : GPR) (other : r ≠ .rsp) :
    (X86.step (seedCall disp) s).regs.get r = s.regs.get r := by
  rw [show X86.step (seedCall disp) s = _ from direct_call s disp live target]
  simp only [Cpu.push, Cpu.setRip, Cpu.setReg, Cpu.writeMem, Regs.get_set_ne _ _ _ _ other.symm]

theorem expand_call_bindings {base authority root}
    (live : root.ms = none)
    (ready : SeedCallPlacement entryImage base authority (execute expandSetup (savedCaller root)) 27
      (1040#64 - 32#64)) :
    let entered := X86.step (seedCall (1040#64 - 32#64)) (execute expandSetup (savedCaller root))
    entered.rip = expandBase base ∧ entered.ms = none ∧
      entered.regs.get .rdi = root.regs.get .rdi ∧ entered.regs.get .rsi = root.regs.get .rsp - 248#64 ∧
      entered.regs.get .rsp = root.regs.get .rsp - 256#64 ∧ entered.regs.get .rbx = root.regs.get .rsi ∧
      entered.mem.readSize .q (entered.regs.get .rsp) = base + 32#64 := by
  let s := execute expandSetup (savedCaller root)
  let disp := 1040#64 - 32#64
  have head := saved_caller_effect root live
  have a := expandArguments (savedCaller root) head.1
  have whereStack : (savedCaller root).regs.get .rsp = root.regs.get .rsp - 248#64 := by
    rw [head.2.2.1, Regs.get_set_same]
  have v := Crypto.SHA512Block.X86_64.machineSeedCall_replays decode entryImage base authority s 27 disp
    (by decide) entry_decodes.2.2.1 ready
  have kept (r : GPR) (other : r ≠ .rsp) :
      (savedCaller root).regs.get r = root.regs.get r := by rw [head.2.2.1, Regs.get_set_ne _ _ _ _ other.symm]
  refine ⟨v.pc.trans ?_, v.live, (call_regs s disp ready.live ready.canonical .rdi (by decide)).trans
    (a.1.trans (kept _ (by decide))), (call_regs s disp ready.live ready.canonical .rsi (by decide)).trans
    (a.2.1.trans whereStack), ?_, (call_regs s disp ready.live ready.canonical .rbx (by decide)).trans
    (a.2.2.1.trans (kept _ (by decide))), v.returnWord.trans ?_⟩
  · rw [ready.site]
    unfold disp expandBase
    bv_omega
  · rw [v.stack, a.2.2.2.1, whereStack, BitVec.sub_sub]
    rfl
  · rw [ready.site, BitVec.add_assoc]
    rfl

theorem multiply_call_bindings {base authority before}
    (live : before.ms = none) (pc : before.rip = base + 32#64)
    (ready : SeedCallPlacement entryImage base authority (execute mulSetup before) 48
      (2640#64 - 53#64)) :
    let entered := X86.step (seedCall (2640#64 - 53#64)) (execute mulSetup before)
    entered.rip = mulBase base ∧ entered.ms = none ∧
      entered.regs.get .rdi = before.regs.get .rsp ∧ entered.regs.get .rsi = base + 7352#64 ∧
      entered.regs.get .rdx = before.regs.get .rsp + 64#64 ∧ entered.regs.get .rsp = before.regs.get .rsp - 8#64 ∧
      entered.mem.readSize .q (entered.regs.get .rsp) = base + 53#64 := by
  let s := execute mulSetup before
  let disp := 2640#64 - 53#64
  have a := multiplyArguments before live
  have v := Crypto.SHA512Block.X86_64.machineSeedCall_replays decode entryImage base authority s 48 disp
    (by decide) entry_decodes.2.2.2.2.1 ready
  refine ⟨v.pc.trans ?_, v.live, (call_regs s disp ready.live ready.canonical .rdi (by decide)).trans a.1,
    (call_regs s disp ready.live ready.canonical .rsi (by decide)).trans (a.2.1.trans ?_),
    (call_regs s disp ready.live ready.canonical .rdx (by decide)).trans a.2.2.1,
    v.stack.trans (congrArg (· - 8#64) a.2.2.2.1), v.returnWord.trans ?_⟩
  · rw [ready.site]
    unfold disp mulBase
    bv_omega
  · rw [pc, BitVec.add_assoc]
    rfl
  · rw [ready.site, BitVec.add_assoc]
    rfl

theorem encode_call_bindings {base authority before}
    (live : before.ms = none)
    (ready : SeedCallPlacement entryImage base authority (execute encodeSetup before) 61 (4688#64 - 66#64)) :
    let entered := X86.step (seedCall (4688#64 - 66#64)) (execute encodeSetup before)
    entered.rip = encodeBase base ∧ entered.ms = none ∧
      entered.regs.get .rdi = before.regs.get .rsp + 64#64 ∧ entered.regs.get .rsi = before.regs.get .rbx ∧
      entered.regs.get .rsp = before.regs.get .rsp - 8#64 ∧
      entered.mem.readSize .q (entered.regs.get .rsp) = base + 66#64 := by
  let s := execute encodeSetup before
  let disp := 4688#64 - 66#64
  have a := encodeArguments before live
  have v := Crypto.SHA512Block.X86_64.machineSeedCall_replays decode entryImage base authority s 61 disp
    (by decide) entry_decodes.2.2.2.2.2.2.1 ready
  refine ⟨v.pc.trans ?_, v.live, (call_regs s disp ready.live ready.canonical .rdi (by decide)).trans a.1,
    (call_regs s disp ready.live ready.canonical .rsi (by decide)).trans a.2.1,
    v.stack.trans (congrArg (· - 8#64) a.2.2.1), v.returnWord.trans ?_⟩
  · rw [ready.site]
    unfold disp encodeBase
    bv_omega
  · rw [ready.site, BitVec.add_assoc]
    rfl

end Crypto.Ed25519.PublicKey.X86_64.Qualified
