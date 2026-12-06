import Proofs.Ed25519PublicKey.X86CallerPointCore
import Proofs.Ed25519PublicKey.X86PointMulRoundTrace

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Ed25519.PublicKey.RISCV64 (PointOperation)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.SHA512Block.X86_64
open Crypto.X86_64.FieldReplay (loaded)

def roundArgumentOffset : PointOperation → Nat
  | .addition => 374
  | .doubling => 363

def roundCallOffset : PointOperation → Nat
  | .addition => 393
  | .doubling => 369

def roundTargetOffset : PointOperation → Val
  | .addition => 640#64
  | .doubling => 1504#64

def roundCallReady (op : PointOperation) (s : Cpu) := run (mulSetupCode op) s
def roundCallEntry (op : PointOperation) (s : Cpu) :=
  step (seedCall (mulSetupDisplacement op)) (roundCallReady op s)

private theorem roundArgument_effect (op : PointOperation) (s : Cpu) (live : s.ms = none) :
    (roundCallReady op s).ms = none := by
  cases op
  · let a := mulAddArgs[0]!
    let b := Crypto.Poly1305.X86_64.move .rsi .rsp
    let c := mulAddArgs[2]!
    change (step c (step b (step a s))).ms = none
    have first : (step a s).ms = none := by
      unfold a mulAddArgs
      change (step ⟨.lea .q .rdi {base := some .rsp, disp := 128#64}, 8⟩ s).ms = none
      rw [step_lea .q .rdi _ live rfl]
      exact live
    have second : (step b (step a s)).ms = none :=
      (congrArg Cpu.ms (Crypto.Poly1305.X86_64.move_effect (step a s) .rsi .rsp first)).trans first
    unfold c mulAddArgs
    change (step ⟨.lea .q .rdx {base := some .rsp, disp := 256#64}, 8⟩ (step b (step a s))).ms = none
    rw [step_lea .q .rdx _ second rfl]
    exact second
  · let first := step (Crypto.Poly1305.X86_64.move .rdi .rsp) s
    have ready : first.ms = none :=
      (congrArg Cpu.ms (Crypto.Poly1305.X86_64.move_effect s .rdi .rsp live)).trans live
    exact (congrArg Cpu.ms (Crypto.Poly1305.X86_64.move_effect first .rsi .rsp ready)).trans ready

private theorem roundArgument_keeps (op : PointOperation) (s : Cpu) (live : s.ms = none)
    (r : GPR) (outside : r ≠ .rdi ∧ r ≠ .rsi ∧ r ≠ .rdx) :
    (roundCallReady op s).regs.get r = s.regs.get r := by
  cases op
  · let a := mulAddArgs[0]!
    let b := Crypto.Poly1305.X86_64.move .rsi .rsp
    let c := mulAddArgs[2]!
    have first : step a s = {s with
        regs := s.regs.set .rdi (s.regs.get .rsp + 128#64), rip := s.rip + 8#64} := by
      change step ⟨.lea .q .rdi {base := some .rsp, disp := 128#64}, 8⟩ s = _
      rw [step_lea .q .rdi _ live rfl]
      simp [Ea.offset, Value.writeView_q]
    have alive : (step a s).ms = none := (congrArg Cpu.ms first).trans live
    have second := Crypto.Poly1305.X86_64.move_effect (step a s) .rsi .rsp alive
    let next := step b (step a s)
    have awake : next.ms = none := (congrArg Cpu.ms second).trans alive
    have third : step c next =
        {next with regs := next.regs.set .rdx (next.regs.get .rsp + 256#64), rip := next.rip + 8#64} := by
      change step ⟨.lea .q .rdx {base := some .rsp, disp := 256#64}, 8⟩ _ = _
      rw [step_lea .q .rdx _ awake rfl]
      simp [Ea.offset, Value.writeView_q]
    change (step c next).regs.get r = _
    rw [third, Regs.get_set_ne _ _ _ _ outside.2.2.symm,
      show next = _ from second, Regs.get_set_ne _ _ _ _ outside.2.1.symm,
      first, Regs.get_set_ne _ _ _ _ outside.1.symm]
  · let a := Crypto.Poly1305.X86_64.move .rdi .rsp
    let b := Crypto.Poly1305.X86_64.move .rsi .rsp
    have first := Crypto.Poly1305.X86_64.move_effect s .rdi .rsp live
    have ready : (step a s).ms = none := (congrArg Cpu.ms first).trans live
    have second := Crypto.Poly1305.X86_64.move_effect (step a s) .rsi .rsp ready
    change (step b (step a s)).regs.get r = _
    rw [show step b (step a s) = _ from second, Regs.get_set_ne _ _ _ _ outside.2.1.symm,
      show step a s = _ from first, Regs.get_set_ne _ _ _ _ outside.1.symm]

private theorem roundArgs_grants (op : PointOperation) (s : Cpu) (auth : Authority) :
    observedDataGrants auth (mulSetupCode op) s := by
  cases op
  · exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  · exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

structure CallerPointRoundDispatch (op : PointOperation) (base : Val) (auth : Authority) (s : Cpu) : Prop where
  args : PointMulAccess base auth s (mulSetupCode op)
  call : SeedCallPlacement pointMulImage base auth (roundCallReady op s) (roundCallOffset op) (mulSetupDisplacement op)
  native : MachineSeedCallView pointDecode pointMulImage base auth (roundCallReady op s)
    (roundCallEntry op s) (mulSetupDisplacement op)
  stack : (roundCallEntry op s).regs.get .rsp = s.regs.get .rsp - 8#64
  pc : (roundCallEntry op s).rip = base + roundTargetOffset op
  link : (roundCallEntry op s).mem.readSize .q ((roundCallEntry op s).regs.get .rsp) =
    base + BitVec.ofNat 64 (roundCallOffset op + 5)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem callerRoundPointDispatch_fromMemory {op base auth s}
    (code : CodeAuthority pointMulImage base auth) (text : loaded pointMulImage base s)
    (origin : s.rip = base + BitVec.ofNat 64 (roundArgumentOffset op)) (live : s.ms = none)
    (linkStack : FieldWriteBytes auth (s.regs.get .rsp - 8#64) 8)
    (target : canonical (base + roundTargetOffset op) = true) :
    CallerPointRoundDispatch op base auth s := by
  let ready := roundCallReady op s
  let called := roundCallEntry op s
  let effect := mulSetup_view op s live
  have awake := roundArgument_effect op s live
  have valid : checkedFragment pointDecode pointMulImage (roundArgumentOffset op) (mulSetupCode op) = true :=
    by cases op <;> decide +kernel
  have args := fragmentPlacement_fromText valid origin text code (roundArgs_grants op s auth) awake
  have readyPC : ready.rip = base + BitVec.ofNat 64 (roundCallOffset op) := by
    rw [show ready.rip = _ from effect.pc, origin, BitVec.add_assoc]
    cases op <;> rfl
  have jump : ready.rip + 5#64 + mulSetupDisplacement op = base + roundTargetOffset op := by
    rw [readyPC, BitVec.add_assoc, BitVec.add_assoc]
    cases op <;> rfl
  have extent : roundCallOffset op + 5 < Crypto.Keccak256.byteLength pointMulImage := by cases op <;> decide +kernel
  have call : SeedCallPlacement pointMulImage base auth ready (roundCallOffset op) (mulSetupDisplacement op) := by
    refine ⟨readyPC, fragment_keepsText args code text, awake, ⟨?_, ?_⟩, jump.symm ▸ target⟩
    · rintro p ⟨j, fit, eq⟩
      change j < 5 at fit
      subst p
      rw [readyPC, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact code.code _ (by omega)
    · intro event member p region
      unfold seedCallAccess at member
      rw [List.mem_singleton] at member
      subst event
      obtain ⟨j, fit, atAddress⟩ := region
      change j < 8 at fit
      subst p
      rw [show ready.regs.get .rsp = _ from effect.stack]
      exact linkStack j fit
  have native : MachineSeedCallView pointDecode pointMulImage base auth ready called (mulSetupDisplacement op) := by
    apply machineSeedCall_replays pointDecode pointMulImage base auth _ _ _ _ _ call <;> cases op <;> decide +kernel
  have stack : called.regs.get .rsp = s.regs.get .rsp - 8#64 :=
    native.stack.trans (congrArg (· - 8#64) effect.stack)
  have pc : called.rip = base + roundTargetOffset op := by
    have stepped := Crypto.HMACSHA256.X86_64.direct_call ready (mulSetupDisplacement op) awake call.canonical
    rw [show called = _ from stepped]
    exact jump
  have ret : called.mem.readSize .q (called.regs.get .rsp) = base + BitVec.ofNat 64 (roundCallOffset op + 5) := by
    rw [show called.mem.readSize .q (called.regs.get .rsp) = _ from native.returnWord, readyPC, BitVec.add_assoc,
      ← show BitVec.ofNat 64 5 = 5#64 from rfl, ← BitVec.ofNat_add]
  exact ⟨args, call, native, stack, pc, ret⟩

theorem roundCall_preserves {op base auth s} (call : CallerPointRoundDispatch op base auth s)
    (live : s.ms = none) (r : GPR) (safe : r ≠ .rsp ∧ r ≠ .rdi ∧ r ≠ .rsi ∧ r ≠ .rdx) :
    (roundCallEntry op s).regs.get r = s.regs.get r :=
  (pushed_preserves (roundCallReady op s) (mulSetupDisplacement op) call.call.live call.call.canonical r safe.1).trans
    (roundArgument_keeps op s live r safe.2)

end Crypto.Ed25519.PublicKey.X86_64
