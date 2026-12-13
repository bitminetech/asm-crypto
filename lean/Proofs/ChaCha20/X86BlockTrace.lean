import Proofs.ChaCha20.X86BlockReplay

namespace Crypto.ChaCha20.X86_64

open X86
open Crypto.X86_64 (Event isReturn)
open Crypto.Keccak256.X86_64 (run_live_before step_live_before)

structure SameBlockAddresses (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  key : keyAddress s = keyAddress t
  counter : counterAddress s = counterAddress t
  nonce : nonceAddress s = nonceAddress t
  output : outputAddress s = outputAddress t
  stack : s.regs.get .rsp = t.regs.get .rsp

private theorem SameBlockAddresses.after {s t a b : Cpu} (shared : SameBlockAddresses s t)
    (pc : a.rip = b.rip)
    (first : ∀ r : GPR, r ≠ .rax → a.regs.get r = s.regs.get r)
    (last : ∀ r : GPR, r ≠ .rax → b.regs.get r = t.regs.get r) : SameBlockAddresses a b := by
  refine ⟨pc, ?_, ?_, ?_, ?_, ?_⟩
  · rw [keyAddress, keyAddress, first .rdi (by decide), last .rdi (by decide)]
    exact shared.key
  · rw [counterAddress, counterAddress, first .rsi (by decide), last .rsi (by decide)]
    exact shared.counter
  · rw [nonceAddress, nonceAddress, first .rdx (by decide), last .rdx (by decide)]
    exact shared.nonce
  · rw [outputAddress, outputAddress, first .rcx (by decide), last .rcx (by decide)]
    exact shared.output
  · rw [first .rsp (by decide), last .rsp (by decide), shared.stack]

def observations : List Instr → Cpu → List Event
  | [], _ => []
  | i :: tail, s => (s.rip, i, (accessed i s).getD []) :: observations tail (step i s)

theorem BlockReplay.observed {base : Val} {authority : Crypto.Baseline.Authority} {s t : Cpu}
    {code : List Instr} {events : List Event} (run : BlockReplay base authority s code events t) :
    observations code s = events := by
  induction run with
  | nil => rfl
  | step _ _ _ observe _ _ ih =>
    simp only [observations, observe, Option.getD_some, ih]

private def timerAfter (i : Instr) (before : Bool) : Bool :=
  match i.op with
  | .mov .d (.reg .rax) (.imm _) => true
  | _ => before

private def flagsAfter (i : Instr) (timer : Bool) : Bool :=
  match i.op with
  | .un .dec .d (.reg .rax) => timer
  | _ => false

private def admitted (i : Instr) (flags : Bool) (last : Bool) : Bool :=
  match i.op with
  | .jcc .ne _ => flags
  | .ret => last
  | _ => linear i.op

private def publicPath : List Instr → Bool → Bool → Bool
  | [], _, _ => true
  | i :: tail, timer, flags =>
    (admitted i flags tail.isEmpty && blockForm i.op) &&
      publicPath tail (timerAfter i timer) (flagsAfter i timer)

private structure PublicClock (timer flags : Bool) (s t : Cpu) : Prop where
  count : timer = true → s.regs.get .rax = t.regs.get .rax
  zero : flags = true → s.flags.zf = t.flags.zf

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6600000 in
set_option linter.unusedSimpArgs false in
private theorem clock_step (i : Instr) (s t : Cpu) (timer flags : Bool)
    (shape : blockForm i.op = true) (liveA : s.ms = none) (liveB : t.ms = none)
    (unlocked : i.op.lockIllegal = false) (same : PublicClock timer flags s t) :
    PublicClock (timerAfter i timer) (flagsAfter i timer) (step i s) (step i t) := by
  rcases i with ⟨op, len⟩
  have form : BlockOp op := ((blockOp op).get shape).down
  have sameCount := same.count
  clear same
  cases form
  all_goals constructor
  all_goals intro valid
  all_goals try contradiction
  all_goals
    simp only [timerAfter, flagsAfter, Instr.op] at valid
  all_goals try contradiction
  all_goals try have equal := sameCount valid
  all_goals
    simp (config := { decide := true }) [step, Cpu.stopped, liveA, liveB, unlocked,
      Cpu.setRip, Cpu.setRipChecked, Cpu.setXmm, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg,
      Cpu.setFlags, Cpu.halt, Cpu.writeMem128, Cpu.writeMem, Cpu.getReg, Flags.dec, Flags.sub,
      VMovKind.aligned, VBinKind.isMinMax, vbinFlags, Cpu.withSimd, wellFormed2, Operand.isMem,
      Regs.get_set_ne, *]
  all_goals repeat' split
  all_goals first | exact equal | rfl | contradiction

private theorem allowed_pc (i : Instr) (s t : Cpu) (flags : Bool) (accepted : admitted i flags false = true)
    (pc : s.rip = t.rip) (same : flags = true → s.flags.zf = t.flags.zf)
    (liveA : (step i s).ms = none) (liveB : (step i t).ms = none) (form : blockForm i.op = true) :
    (step i s).rip = (step i t).rip := by
  have straight (i : Instr) (seq : linear i.op = true) (a : (step i s).ms = none)
      (b : (step i t).ms = none) : (step i s).rip = (step i t).rip := by
    rw [linear_pc i s seq a, linear_pc i t seq b, pc]
  rcases i with ⟨op, len⟩
  have parsed : BlockOp op := ((blockOp op).get form).down
  cases parsed
  all_goals try exact straight _ rfl liveA liveB
  case ret => contradiction
  case branch disp =>
    have zf := same accepted
    have sLive := step_live_before ⟨.jcc .ne disp, len⟩ s liveA
    have tLive := step_live_before ⟨.jcc .ne disp, len⟩ t liveB
    simp [step, Cpu.stopped, sLive, tLive, Cc.eval, pc, zf, Cpu.setRipChecked, Cpu.setRip, Cpu.halt]
    split <;> (try split) <;> rfl

private theorem no_return {i : Instr} {flags : Bool} (known : admitted i flags false = true) :
    isReturn i = false := by
  rcases i with ⟨op, len⟩
  cases op <;> first | rfl | contradiction

private theorem AddressPath.executed {base : Val} {s t : Cpu} {code : List Instr}
    (path : AddressPath base s code t) : execute code s = t := by
  induction path with
  | nil => rfl
  | step _ _ _ _ ih => exact ih

theorem live_without_lock (i : Instr) (s : Cpu) (live : s.ms = none) (next : (step i s).ms = none) :
    i.op.lockIllegal = false := by
  cases locked : i.op.lockIllegal
  · rfl
  · unfold step at next
    simp only [Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false, locked, if_true, Cpu.halt] at next
    contradiction

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5800000 in
private theorem public_events {base : Val} {s t a b : Cpu} {code : List Instr} {timer flags : Bool}
    (left : AddressPath base s code a) (right : AddressPath base t code b)
    (liveA : a.ms = none) (liveB : b.ms = none) (same : SameBlockAddresses s t)
    (clock : PublicClock timer flags s t) (known : publicPath code timer flags = true) :
    observations code s = observations code t := by
  induction left generalizing t b timer flags with
  | nil => rfl
  | @step s a off i tail pc fits decoded rest ih =>
    cases right with
    | @step _ _ _ _ _ _ _ _ next =>
      have memory := block_public_operands decoded s t same.pc same.key same.counter same.nonce same.output same.stack
      have first : (s.rip, i, (accessed i s).getD []) = (t.rip, i, (accessed i t).getD []) := by
        rw [same.pc, memory]
      cases tail with
      | nil => exact congrArg (fun event => [event]) first
      | cons j more =>
        change ((admitted i flags false && blockForm i.op) &&
          publicPath (j :: more) (timerAfter i timer) (flagsAfter i timer)) = true at known
        simp only [Bool.and_eq_true] at known
        have doneA : (execute (j :: more) (step i s)).ms = none := rest.executed ▸ liveA
        have doneB : (execute (j :: more) (step i t)).ms = none := next.executed ▸ liveB
        have readyA := run_live_before (j :: more) (step i s) doneA
        have readyB := run_live_before (j :: more) (step i t) doneB
        have beforeA := step_live_before i s readyA
        have beforeB := step_live_before i t readyB
        have unchangedA (r : GPR) (hr : r ≠ .rax) :=
          address_registers i s known.1.2 (no_return known.1.1) beforeA r hr
        have unchangedB (r : GPR) (hr : r ≠ .rax) :=
          address_registers i t known.1.2 (no_return known.1.1) beforeB r hr
        have nextPC := allowed_pc i s t flags known.1.1 same.pc clock.zero readyA readyB known.1.2
        have after := same.after nextPC unchangedA unchangedB
        have ticking := clock_step i s t timer flags known.1.2 beforeA beforeB
          (live_without_lock i s beforeA readyA) clock
        exact congrArg₂ List.cons first (ih next liveA liveB after ticking known.2)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 24000000 in
private theorem public_code : publicPath blockPath false false = true := by decide +kernel

theorem block_public_trace {base : Val} {s t : Cpu} (same : SameBlockAddresses s t)
    (entryA : BlockEntry s) (entryB : BlockEntry t) (pc : s.rip = base) :
    observations blockPath s = observations blockPath t := by
  have live {s : Cpu} (h : s.stopped = false) : s.ms = none :=
    Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp h)
  exact public_events (block_path s pc entryA) (block_path t (same.pc.symm.trans pc) entryB)
    (live (block_serial s entryA).live) (live (block_serial t entryB).live) same
    ⟨by intro no; contradiction, by intro no; contradiction⟩ public_code

end Crypto.ChaCha20.X86_64
