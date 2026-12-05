import Proofs.KzgFrInverse.ARMPublicFinish
import Proofs.KzgFrInverse.ARMSchedule

namespace Crypto.Kzg.FrInverse.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule replay_linked)
open Crypto.AES128CTR.ARM64 (PublicRegisters checkPublicFragment replay_public call_observation_public)
open Crypto.Poly1305.ARM64 (Replay fragment_replay checkStraightLine_permitted)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (restoreCode saveCode)

structure PublicCall {base : Word} (a b : Invocation base) : Prop where
  stack : a.cpu.sp = b.cpu.sp
  output : a.cpu.readReg64 .x0 = b.cpu.readReg64 .x0
  input : a.cpu.readReg64 .x1 = b.cpu.readReg64 .x1
  link : a.cpu.readReg64 .lr = b.cpu.readReg64 .lr

private theorem entry_replay {base : Word} (c : Invocation base) :
    ∃ events, Replay (imageAt base .inverse) c.cpu inverseEnter events (saved c.cpu) := by
  have entered := save_effect c.cpu c.frame_grants
  have pc : c.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using c.pc
  have alive : (saved c.cpu).status = .Running := c.alive
  obtain ⟨events, path⟩ := fragment_replay inverse_entry_fetched pc c.code ((congrArg State.status entered).trans alive)
  rw [entered] at path
  exact ⟨events, path⟩

private theorem jump_power {base : Word} (c : Invocation base) {events : List InstructionObservation}
    (prefixRun : Replay (imageAt base .inverse) c.cpu inverseEnter events (saved c.cpu)) :
    LinkedExecution (imageAt base) (saved c.cpu) [instructionObservation enterPower (saved c.cpu)] (enteredPower c.cpu) := by
  have loaded := prefixRun.keeps_code (checkStraightLine_permitted inverse_entry_fetched) c.code
  have relative : ((saved c.cpu).pc - base).toNat = 0x20 := by
    change (c.cpu.pc + 32#64 - base).toNat = _
    rw [c.pc, address_delta]
    rfl
  have site := declared_instruction arm64InverseInstructions base (saved c.cpu).pc 0x20 enterPower relative inverse_call_fetched
  have fetched := loaded_fetch_of_fetch (prog := imageAt base .inverse) loaded site
  have jumped := enter_power_effect c.cpu
  have running : (execute enterPower (saved c.cpu)).status = .Running :=
    (congrArg State.status jumped).trans ((power_entry_registers c.cpu).1.trans c.alive)
  have branch : LinkedExecution (imageAt base) (saved c.cpu) [instructionObservation enterPower (saved c.cpu)]
      (execute enterPower (saved c.cpu)) :=
    LinkedExecution.step (imageAt := imageAt base) (routine := Image.inverse) (.call _) c.alive site fetched (.nil _ running)
  exact jumped ▸ branch

private def inverseAdr : List Instr :=
  [.adr false .x2 (BitVec.ofNat 64 (arm64ExponentOffset - 0x1c))]

private theorem inverse_adr_public : checkPublicFragment [] inverseAdr = true := by decide +kernel

private theorem inverse_adr_trace {image : Program} {s t u v : State} {a b : List InstructionObservation}
    (left : Replay image s inverseAdr a u) (right : Replay image t inverseAdr b v)
    (initial : PublicRegisters [] s t) :
    a = b ∧ PublicRegisters [] u v :=
  replay_public left right initial (by intro flags; contradiction) inverse_adr_public

private theorem entry_paired {base : Word} {a b : Invocation base} (shared : PublicCall a b) :
    ∃ events, events.length = 9 ∧ LinkedExecution (imageAt base) a.cpu events (enteredPower a.cpu) ∧
      LinkedExecution (imageAt base) b.cpu events (enteredPower b.cpu) := by
  obtain ⟨_, left⟩ := entry_replay a
  obtain ⟨_, right⟩ := entry_replay b
  have traceEq : ∃ (ea eb : List InstructionObservation), ea = eb ∧
      Replay (imageAt base .inverse) a.cpu inverseEnter ea (saved a.cpu) ∧
      Replay (imageAt base .inverse) b.cpu inverseEnter eb (saved b.cpu) ∧
      PublicRegisters [] (saved a.cpu) (saved b.cpu) := by
    have ls := left
    have rs := right
    have split : inverseEnter = saveCode 96 ++ inverseAdr := rfl
    rw [split] at ls rs
    obtain ⟨leftFrame, leftAdr, allL, saveL, adrL⟩ := split_replay (saveCode 96) _ ls
    obtain ⟨rightFrame, rightAdr, allR, saveR, adrR⟩ := split_replay (saveCode 96) _ rs
    obtain ⟨one, frameKnown⟩ := save_public saveL saveR a.frame_grants b.frame_grants (a.pc.trans b.pc.symm) shared.stack
    obtain ⟨two, atCall⟩ := inverse_adr_trace adrL adrR frameKnown
    exact ⟨_, _, allL.trans ((congrArg₂ List.append one two).trans allR.symm), left, right, atCall⟩
  obtain ⟨la, _, paired, left, right, ready⟩ := traceEq
  have branches := call_observation_public (BitVec.ofInt 64 (arm64PowerDelta - 0x20)) ready.pc ready.stack
  have jumpPair : instructionObservation enterPower (saved a.cpu) = instructionObservation enterPower (saved b.cpu) := branches
  have allowed := checkStraightLine_permitted inverse_entry_fetched
  have pathA := replay_linked (imageAt := imageAt base) (routine := Image.inverse) left allowed
  have pathB := replay_linked (imageAt := imageAt base) (routine := Image.inverse) right allowed
  have count : (la ++ [instructionObservation enterPower (saved a.cpu)]).length = 9 := by
    rw [List.length_append, left.event_count]
    rfl
  have both := pathB.append (jump_power b right)
  rw [← paired, ← jumpPair] at both
  exact ⟨_, count, pathA.append (jump_power a left), both⟩

private theorem outer_return {base : Word} (c : Invocation base) {mid : State}
    (body : PowerResult base (enteredPower c.cpu) mid)
    (loaded : (imageAt base .inverse).CodeLoaded mid.mem) :
    ∃ obs, Replay (imageAt base .inverse) mid (restoreCode 96#64) obs (runDecoded (restoreCode 96#64) mid) := by
  have pc : mid.pc = base + BitVec.ofNat 64 0x24 := by
    rw [body.pc]
    have lr := (power_entry_registers c.cpu).2.2.2.2.2.2.2
    rw [lr, c.pc]
  have restoration := c.restored body
  have running := (restore_effect restoration).2.2.2.1.trans body.status
  exact fragment_replay inverse_exit_fetched pc loaded running

attribute [local irreducible] serial powerResult enteredPower

theorem inverse_paired {base : Word} {a b : Invocation base} (shared : PublicCall a b) :
    ∃ events, events.length ≤ 114814 ∧ LinkedExecution (imageAt base) a.cpu events (serial a.cpu) ∧
      LinkedExecution (imageAt base) b.cpu events (serial b.cpu) := by
  let s := enteredPower a.cpu
  let t := enteredPower b.cpu
  let u := powerResult s
  let v := powerResult t
  obtain ⟨x, countX, startS, startT⟩ := entry_paired shared
  rcases power_entry_registers a.cpu with ⟨_, _, _, spS, dstS, srcS, expS, lrS⟩
  rcases power_entry_registers b.cpu with ⟨_, _, _, spT, dstT, srcT, expT, lrT⟩
  have stack : s.sp = t.sp := spS.trans ((congrArg (· - 96#64) shared.stack).trans spT.symm)
  have output : s.readReg64 .x0 = t.readReg64 .x0 := dstS.trans (shared.output.trans dstT.symm)
  have input : s.readReg64 .x1 = t.readReg64 .x1 := srcS.trans (shared.input.trans srcT.symm)
  have exponent : s.readReg64 .x2 = t.readReg64 .x2 := expS.trans ((congrArg exponentBase (a.pc.trans b.pc.symm)).trans expT.symm)
  have link : s.readReg64 .lr = t.readReg64 .lr := lrS.trans ((congrArg (· + 36#64) (a.pc.trans b.pc.symm)).trans lrT.symm)
  obtain ⟨y, countY, bodyS, bodyT⟩ := a.inner_inputs.paired b.inner_inputs stack output input exponent link
  have fullS := startS.append bodyS
  have fullT := startT.append bodyT
  have resultS : PowerResult base s u := run_power a.inner_inputs
  have resultT : PowerResult base t v := run_power b.inner_inputs
  have restoreS := a.restored resultS
  have restoreT := b.restored resultT
  obtain ⟨q, endS⟩ := outer_return a resultS (fullS.keeps_code a.code)
  obtain ⟨r, endT⟩ := outer_return b resultT (fullT.keeps_code b.code)
  have trace := restore_public endS endT restoreS restoreT (resultS.pc.trans (link.trans resultT.pc.symm))
    (resultS.sp.trans (stack.trans resultT.sp.symm)) shared.link
  have allowed := checkStraightLine_permitted inverse_exit_fetched
  have lastS := replay_linked (imageAt := imageAt base) (routine := Image.inverse) endS allowed
  have lastT := replay_linked (imageAt := imageAt base) (routine := Image.inverse) endT allowed
  unfold serial
  change ∃ events, events.length ≤ 114814 ∧ LinkedExecution (imageAt base) a.cpu events (runDecoded (restoreCode 96#64) u) ∧
    LinkedExecution (imageAt base) b.cpu events (runDecoded (restoreCode 96#64) v)
  have budget : ((x ++ y) ++ q).length ≤ 114814 := by
    rw [List.length_append, List.length_append, countX, endS.event_count]
    change 9 + y.length + 7 ≤ 114814
    omega
  exact ⟨(x ++ y) ++ q, budget, fullS.append lastS, fullT.append (trace.symm ▸ lastT)⟩

theorem scheduled_public {base : Word} {a b : Invocation base} (publicState : PublicCall a b)
    (envA : a.Environment) (envB : b.Environment) (tick : Nat) :
    ∃ events outA outB, LinkedSchedule (imageAt base) envA tick a.cpu events outA ∧
      LinkedSchedule (imageAt base) envB tick b.cpu events outB := by
  obtain ⟨trace, _, one, two⟩ := inverse_paired publicState
  obtain ⟨outA, left, _, _⟩ := one.scheduled envA a.permissions tick a.cpu rfl (fun _ _ => rfl)
  obtain ⟨outB, right, _, _⟩ := two.scheduled envB b.permissions tick b.cpu rfl (fun _ _ => rfl)
  exact ⟨trace, outA, outB, left, right⟩

end Crypto.Kzg.FrInverse.ARM64
