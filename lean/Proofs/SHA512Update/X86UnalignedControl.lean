import Proofs.SHA512Update.X86Unaligned
import Proofs.SHA512Update.X86CallSites

namespace Crypto.SHA512Update.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.SHA512CallerRebindImage.X86_64 (update)
open Crypto.SHA512Blocks.X86_64.Caller (RepairedUpdateAccess LinkedReplay matchedFragment updateFetch)
open Crypto.SHA512Blocks.X86_64 (argumentBlocks returned CompressorResult snapshot)
open Crypto.ChaCha20.X86_64 (below)

def slowCompare : Instr := ⟨.bin .cmp .q (.reg .r12) (.imm 128#64), 7⟩
def slowBranch : Instr := ⟨.jcc .b (-62#64), 2⟩
def slowGate : List Instr := [slowCompare, slowBranch]

def slowSetup : List Instr :=
  [⟨.lea .q .rdi {base := some .rbx, disp := 72#64}, 4⟩,
    ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩]

def slowAdvance : List Instr :=
  [⟨.bin .add .q (.reg .rbp) (.imm 128#64), 7⟩,
    ⟨.bin .sub .q (.reg .r12) (.imm 128#64), 7⟩]

def slowBack : Instr := ⟨.jmp (.rel (-74#64)), 2⟩

set_option maxRecDepth 8192 in
theorem slow_decode :
    ((update.drop 73).take 4).mapM seedDecode = some (slowGate ++ slowSetup) ∧
    ((update.drop 82).take 2).mapM seedDecode = some slowAdvance ∧
    (update.drop 89).head?.bind seedDecode = some slowBack := by decide +kernel

theorem slow_gate_effect (s : Cpu) (live : s.ms = none) (tail : canonical (s.rip - 53#64) = true) :
    run slowGate s = {s with
      rip := if (s.regs.get .r12).toNat < 128 then s.rip - 53#64 else s.rip + 9#64,
      flags := Flags.sub .q (s.regs.get .r12) 128#64 s.flags} := by
  have c : step slowCompare s = {s with
      rip := s.rip + 7#64
      flags := Flags.sub .q (s.regs.get .r12) 128#64 s.flags} := by
    simp [slowCompare, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg,
      Cpu.setFlags, Cpu.setRip, Value.trunc_q]
  change step slowBranch (step slowCompare s) = _
  have cLive : (step slowCompare s).ms = none := by rw [c]; exact live
  unfold slowBranch
  rw [step_jcc _ _ cLive]
  · rw [c]
    have sub := below (s.regs.get .r12) 128#64 s.flags
    have dst : s.rip + 7#64 + 2#64 + (-62#64) = s.rip - 53#64 := by bv_decide
    have nxt : s.rip + 7#64 + 2#64 = s.rip + 9#64 := by bv_decide
    have pc : (if (Flags.sub .q (s.regs.get .r12) 128#64 s.flags).cf then
      s.rip + 7#64 + 2#64 + (-62#64) else s.rip + 7#64 + 2#64) =
        (if (s.regs.get .r12).toNat < 128 then s.rip - 53#64 else s.rip + 9#64) := by
      rw [show (Flags.sub .q (s.regs.get .r12) 128#64 s.flags).cf = _ from sub, dst, nxt]
      by_cases h : (s.regs.get .r12).toNat < 128 <;> simp [h]
    exact congrArg (fun p => {s with rip := p, flags := Flags.sub .q (s.regs.get .r12) 128#64 s.flags}) pc
  · intro _
    rw [c]
    change canonical (s.rip + 7#64 + 2#64 + (-62#64)) = true
    rwa [show s.rip + 7#64 + 2#64 + (-62#64) = s.rip - 53#64 by bv_decide]

theorem slow_setup_effect (s : Cpu) (live : s.ms = none) :
    let out := run slowSetup s
    out.mem = s.mem ∧ out.ms = none ∧ out.rip = s.rip + 6#64 ∧
      out.regs.get .rdi = s.regs.get .rbx + 72#64 ∧ out.regs.get .rcx = 0#64 ∧
      ∀ r, r ≠ .rdi → r ≠ .rcx → out.regs.get r = s.regs.get r := by
  simp (config := {decide := true}) [slowSetup, step, Cpu.stopped, live,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setRip, Cpu.setReg, Cpu.setFlags, Ea.offset,
    Value.trunc, Value.writeView, Size.mask, BitVec.add_assoc,
    Regs.get_set_ne, Regs.get_set_same]
  intro r a b
  simp [Regs.get_set_ne, Ne.symm a, Ne.symm b]

theorem slow_advance_effect (s : Cpu) (live : s.ms = none) :
    let out := run slowAdvance s
    out.mem = s.mem ∧ out.ms = none ∧ out.rip = s.rip + 14#64 ∧
      out.regs.get .rbp = s.regs.get .rbp + 128#64 ∧ out.regs.get .r12 = s.regs.get .r12 - 128#64 ∧
      ∀ r, r ≠ .rbp → r ≠ .r12 → out.regs.get r = s.regs.get r := by
  simp (config := {decide := true}) [slowAdvance, step, Cpu.stopped, live,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setRip, Cpu.setReg, Cpu.setFlags,
    Value.trunc_q, Value.writeView_q, BitVec.add_assoc, Regs.get_set_ne, Regs.get_set_same,
    Flags.addResult, Flags.subResult]
  intro r a b
  simp [Regs.get_set_ne, Ne.symm a, Ne.symm b]

set_option maxRecDepth 8192 in
theorem slow_back_effect (s : Cpu) (live : s.ms = none) (jump : canonical (s.rip - 72#64) = true) :
    step slowBack s = {s with rip := s.rip - 72#64} := by
  have dst : s.rip + 2#64 + (-74#64) = s.rip - 72#64 := by bv_decide
  have hc : canonical (s.rip + 2#64 + (-74#64)) = true := by rwa [dst]
  unfold slowBack
  rw [step_jmp_rel _ live hc]
  exact congrArg (fun pc => {s with rip := pc}) dst

private theorem slow_gate_observed {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) : blockObservation slowGate s = blockObservation slowGate t := by
  simp [slowGate, slowCompare, slowBranch, blockObservation, Crypto.BlsFpNeg.X86_64.localAccesses,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, step, Cpu.stopped, ls, lt,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.setRip, Cpu.setFlags, pc]

private theorem slow_setup_observed {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) : blockObservation slowSetup s = blockObservation slowSetup t := by
  simp [slowSetup, blockObservation, Crypto.BlsFpNeg.X86_64.localAccesses,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, step, Cpu.stopped, ls, lt,
    Cpu.setRip, Cpu.setReg, pc]

private theorem slow_advance_observed {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) : blockObservation slowAdvance s = blockObservation slowAdvance t := by
  simp [slowAdvance, blockObservation, Crypto.BlsFpNeg.X86_64.localAccesses,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, step, Cpu.stopped, ls, lt,
    Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.setFlags, wellFormed2, Operand.isMem, pc]

def slowStart (s : Cpu) := run slowSetup (run slowGate s)
def slowCopied (s : Cpu) := unalignedPrefix (slowStart s) 128
def slowPrepared (s : Cpu) := run slowAdvance (slowCopied s)
def slowEntered (s : Cpu) := BufferSite.unaligned.enter (slowPrepared s)
def slowReturned (s : Cpu) := returned 1 (slowEntered s)
def slowNext (s : Cpu) := run [slowBack] (slowReturned s)

structure SlowRound (root : Val) (rights : Authority) (s : Cpu) : Prop where
  pc : s.rip = root + 176#64 + 231#64
  live : s.ms = none
  enough : 128 ≤ (s.regs.get .r12).toNat
  canonicalTail : canonical (s.rip - 53#64) = true
  canonicalCopy : canonical (slowStart s).rip = true
  canonicalBack : canonical ((slowReturned s).rip - 72#64) = true
  disjoint : ∀ i < 128, 128 ≤ (s.regs.get .rbp + BitVec.ofNat 64 i - (s.regs.get .rbx + 72#64)).toNat
  gate : RepairedUpdateAccess (root + 176#64) rights s slowGate
  setup : RepairedUpdateAccess (root + 176#64) rights (run slowGate s) slowSetup
  copy : ∀ i < 128, RepairedUpdateAccess (root + 176#64) rights (unalignedPrefix (slowStart s) i) unalignedByte
  advance : RepairedUpdateAccess (root + 176#64) rights (slowCopied s) slowAdvance
  compress : BufferPlacement .unaligned root rights (slowPrepared s)
  back : RepairedUpdateAccess (root + 176#64) rights (slowReturned s) [slowBack]

structure SlowPublic (s t : Cpu) : Prop where
  source : s.regs.get .rbp = t.regs.get .rbp
  context : s.regs.get .rbx = t.regs.get .rbx
  stack : s.regs.get .rsp = t.regs.get .rsp

private theorem slow_gate_open {s root a} (h : SlowRound root a s) :
    run slowGate s = {s with
      rip := s.rip + 9#64
      flags := Flags.sub .q (s.regs.get .r12) 128#64 s.flags} := by
  rw [slow_gate_effect s h.live h.canonicalTail, if_neg (Nat.not_lt.mpr h.enough)]

private theorem slow_ready {s root a} (h : SlowRound root a s) :
    UnalignedEntrance (slowStart s) ∧ (slowStart s).rip = s.rip + 15#64 ∧
      (slowStart s).regs.get .rdi = s.regs.get .rbx + 72#64 ∧
      ∀ r, r ≠ .rdi → r ≠ .rcx → (slowStart s).regs.get r = s.regs.get r := by
  have live : (run slowGate s).ms = none := by rw [slow_gate_open h]; exact h.live
  have setup := slow_setup_effect (run slowGate s) live
  change (slowStart s).mem = _ ∧ (slowStart s).ms = none ∧
    (slowStart s).rip = _ ∧ (slowStart s).regs.get .rdi = _ ∧ (slowStart s).regs.get .rcx = _ ∧
    (∀ r, r ≠ .rdi → r ≠ .rcx → (slowStart s).regs.get r = _) at setup
  have keep (r : GPR) (x : r ≠ .rdi) (y : r ≠ .rcx) :
      (slowStart s).regs.get r = s.regs.get r := by
    refine (setup.2.2.2.2.2 r x y).trans ?_
    rw [slow_gate_open h]
  have source := keep .rbp (by decide) (by decide)
  have target : (slowStart s).regs.get .rdi = s.regs.get .rbx + 72#64 := by
    rw [setup.2.2.2.1, slow_gate_open h]
  have pc : (slowStart s).rip = s.rip + 15#64 := by
    rw [setup.2.2.1, slow_gate_open h]
    simp only [BitVec.add_assoc]
    rfl
  refine ⟨⟨setup.2.2.2.2.1, setup.2.1, h.canonicalCopy, ?_⟩, pc, target, keep⟩
  intro i hi
  rw [source, target]
  exact h.disjoint i hi

private theorem slow_bytes {s root a} (h : SlowRound root a s) :
    UnalignedCopy (slowStart s) (slowCopied s) 128 :=
  let e := (slow_ready h).1
  unaligned_prefix_effect (slowStart s) e.index e.live e.back e.disjoint 128 (by decide)

set_option maxRecDepth 8192 in
theorem slow_round_matched {root a b s t} (left : SlowRound root a s) (right : SlowRound root b t)
    (same : SlowPublic s t) :
    ∃ events, LinkedReplay root a s events (slowNext s) ∧
      LinkedReplay root b t events (slowNext t) ∧
      CompressorResult (slowEntered s) (slowReturned s) (argumentBlocks (snapshot (slowEntered s) 1#64)) ∧
      CompressorResult (slowEntered t) (slowReturned t) (argumentBlocks (snapshot (slowEntered t) 1#64)) := by
  have pc := left.pc.trans right.pc.symm
  obtain ⟨_, gateS, gateT, _⟩ := matchedFragment (updateFetch root) left.gate right.gate
    (slow_gate_observed left.live right.live pc)
  have liveS : (run slowGate s).ms = none := by rw [slow_gate_open left]; exact left.live
  have liveT : (run slowGate t).ms = none := by rw [slow_gate_open right]; exact right.live
  have gatePC : (run slowGate s).rip = (run slowGate t).rip := by
    rw [slow_gate_open left, slow_gate_open right, pc]
  obtain ⟨setupEvents, setupS, setupT, _⟩ := matchedFragment (updateFetch root) left.setup right.setup
    (slow_setup_observed liveS liveT gatePC)
  have readyS := slow_ready left
  have readyT := slow_ready right
  have copyPC := readyS.2.1.trans ((congrArg (· + 15#64) pc).trans readyT.2.1.symm)
  have sourceS := readyS.2.2.2 .rbp (by decide) (by decide)
  have sourceT := readyT.2.2.2 .rbp (by decide) (by decide)
  have source := sourceS.trans (same.source.trans sourceT.symm)
  have dest := readyS.2.2.1.trans ((congrArg (· + 72#64) same.context).trans readyT.2.2.1.symm)
  obtain ⟨_, copyEvents, copyS, copyT⟩ := unaligned_prefix_matched left.copy right.copy
    readyS.1 readyT.1 ⟨copyPC, source, dest⟩ 128 (by decide)
  have x := slow_bytes left
  have y := slow_bytes right
  have nextPC := x.cursor.trans ((congrArg (· + (if 128 = 128 then 20#64 else 0#64)) copyPC).trans y.cursor.symm)
  obtain ⟨advanceEvents, advanceS, advanceT, _⟩ := matchedFragment (updateFetch root) left.advance right.advance
    (slow_advance_observed x.live y.live nextPC)
  have keeps {u c} (h : SlowRound root c u) (r : GPR)
      (p : r ≠ .rdi) (q : r ≠ .rcx) (ix : r ≠ .rax) (d : r ≠ .rbp) (e : r ≠ .r12) :
      (slowPrepared u).regs.get r = u.regs.get r :=
    ((slow_advance_effect (slowCopied u) (slow_bytes h).live).2.2.2.2.2 r d e).trans
      (((slow_bytes h).preserve r ix q).trans ((slow_ready h).2.2.2 r p q))
  have sp := (keeps left .rsp (by decide) (by decide) (by decide) (by decide) (by decide)).trans
    (same.stack.trans (keeps right .rsp (by decide) (by decide) (by decide) (by decide) (by decide)).symm)
  have ctx := (keeps left .rbx (by decide) (by decide) (by decide) (by decide) (by decide)).trans
    (same.context.trans (keeps right .rbx (by decide) (by decide) (by decide) (by decide) (by decide)).symm)
  obtain ⟨coreEvents, coreS, coreT, _, rs, rt⟩ := BufferSite.unaligned.compression_matched left.compress right.compress sp ctx
  have retS := (BufferSite.unaligned.enter_replays left.compress.pc left.compress.live
    left.compress.args left.compress.count left.compress.call).2.2.ret
  have retT := (BufferSite.unaligned.enter_replays right.compress.pc right.compress.live
    right.compress.args right.compress.count right.compress.call).2.2.ret
  have returnPC : (slowReturned s).rip = (slowReturned t).rip :=
    (rs.cursor.trans retS).trans (rt.cursor.trans retT).symm
  obtain ⟨backEvents, backS, backT, _⟩ := matchedFragment (updateFetch root) left.back right.back
    (by change [( (slowReturned s).rip, slowBack, [])] = [((slowReturned t).rip, slowBack, [])]; rw [returnPC])
  change LinkedReplay root a (run slowGate s) setupEvents (slowStart s) at setupS
  change LinkedReplay root b (run slowGate t) setupEvents (slowStart t) at setupT
  have copyLS : LinkedReplay root a (slowStart s) copyEvents (slowCopied s) :=
    LinkedReplay.fromScalar (updateFetch root) copyS
  have copyLT : LinkedReplay root b (slowStart t) copyEvents (slowCopied t) :=
    LinkedReplay.fromScalar (updateFetch root) copyT
  change LinkedReplay root a (slowCopied s) advanceEvents (slowPrepared s) at advanceS
  change LinkedReplay root b (slowCopied t) advanceEvents (slowPrepared t) at advanceT
  change LinkedReplay root a (slowPrepared s) coreEvents (slowReturned s) at coreS
  change LinkedReplay root b (slowPrepared t) coreEvents (slowReturned t) at coreT
  change LinkedReplay root a (slowReturned s) backEvents (slowNext s) at backS
  change LinkedReplay root b (slowReturned t) backEvents (slowNext t) at backT
  have traceS := ((((gateS.append setupS).append copyLS).append advanceS).append coreS).append backS
  have traceT := ((((gateT.append setupT).append copyLT).append advanceT).append coreT).append backT
  refine ⟨_, traceS, ?_, ?_, ?_⟩
  · exact traceT
  · exact rs
  · exact rt

end Crypto.SHA512Update.X86_64
