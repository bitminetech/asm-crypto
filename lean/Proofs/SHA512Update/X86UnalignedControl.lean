import Proofs.SHA512Update.X86FocusedReplay
import Proofs.SHA512Update.X86Unaligned
import Proofs.SHA512Update.X86CallSites

namespace Crypto.SHA512Update.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.SHA512CallerRebindImage.X86_64 (update)
open Crypto.SHA512Blocks.X86_64.Caller (RepairedUpdateAccess updateFetch)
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

theorem slow_gate_observed {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none)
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

structure SlowCopyInputs (s : Cpu) : Prop where
  live : s.ms = none
  enough : 128 ≤ (s.regs.get .r12).toNat
  canonicalTail : canonical (s.rip - 53#64) = true
  canonicalCopy : canonical (slowStart s).rip = true
  disjoint : ∀ i < 128, 128 ≤ (s.regs.get .rbp + BitVec.ofNat 64 i - (s.regs.get .rbx + 72#64)).toNat

theorem SlowRound.copyInputs {root a s} (h : SlowRound root a s) : SlowCopyInputs s :=
  ⟨h.live, h.enough, h.canonicalTail, h.canonicalCopy, h.disjoint⟩

theorem slow_gate_open_from {s} (h : SlowCopyInputs s) :
    run slowGate s = {s with
      rip := s.rip + 9#64
      flags := Flags.sub .q (s.regs.get .r12) 128#64 s.flags} := by
  rw [slow_gate_effect s h.live h.canonicalTail, if_neg (Nat.not_lt.mpr h.enough)]

theorem slow_ready_from {s} (h : SlowCopyInputs s) :
    UnalignedEntrance (slowStart s) ∧ (slowStart s).rip = s.rip + 15#64 ∧
      (slowStart s).regs.get .rdi = s.regs.get .rbx + 72#64 ∧
      ∀ r, r ≠ .rdi → r ≠ .rcx → (slowStart s).regs.get r = s.regs.get r := by
  have live : (run slowGate s).ms = none := by rw [slow_gate_open_from h]; exact h.live
  have setup := slow_setup_effect (run slowGate s) live
  change (slowStart s).mem = _ ∧ (slowStart s).ms = none ∧
    (slowStart s).rip = _ ∧ (slowStart s).regs.get .rdi = _ ∧ (slowStart s).regs.get .rcx = _ ∧
    (∀ r, r ≠ .rdi → r ≠ .rcx → (slowStart s).regs.get r = _) at setup
  have keep (r : GPR) (x : r ≠ .rdi) (y : r ≠ .rcx) :
      (slowStart s).regs.get r = s.regs.get r := by
    refine (setup.2.2.2.2.2 r x y).trans ?_
    rw [slow_gate_open_from h]
  have source := keep .rbp (by decide) (by decide)
  have target : (slowStart s).regs.get .rdi = s.regs.get .rbx + 72#64 := by
    rw [setup.2.2.2.1, slow_gate_open_from h]
  have pc : (slowStart s).rip = s.rip + 15#64 := by
    rw [setup.2.2.1, slow_gate_open_from h]
    simp only [BitVec.add_assoc]
    rfl
  refine ⟨⟨setup.2.2.2.2.1, setup.2.1, h.canonicalCopy, ?_⟩, pc, target, keep⟩
  intro i hi
  rw [source, target]
  exact h.disjoint i hi

theorem slow_bytes_from {s} (h : SlowCopyInputs s) :
    UnalignedCopy (slowStart s) (slowCopied s) 128 :=
  let e := (slow_ready_from h).1
  unaligned_prefix_effect (slowStart s) e.index e.live e.back e.disjoint 128 (by decide)

set_option maxRecDepth 8192 in
theorem slow_round_matched {root a b s t} (left : SlowRound root a s) (right : SlowRound root b t)
    (same : SlowPublic s t) :
    ∃ events, UpdateReplay root a s events (slowNext s) ∧
      UpdateReplay root b t events (slowNext t) ∧
      CompressorResult (slowEntered s) (slowReturned s) (argumentBlocks (snapshot (slowEntered s) 1#64)) ∧
      CompressorResult (slowEntered t) (slowReturned t) (argumentBlocks (snapshot (slowEntered t) 1#64)) ∧ events.length ≤ 12200 := by
  have pc := left.pc.trans right.pc.symm
  obtain ⟨_, gateS, gateT, gateCost⟩ := matchedFragment (updateFetch root) left.gate right.gate
    (slow_gate_observed left.live right.live pc)
  have liveS : (run slowGate s).ms = none := by rw [slow_gate_open_from left.copyInputs]; exact left.live
  have liveT : (run slowGate t).ms = none := by rw [slow_gate_open_from right.copyInputs]; exact right.live
  have gatePC : (run slowGate s).rip = (run slowGate t).rip := by
    rw [slow_gate_open_from left.copyInputs, slow_gate_open_from right.copyInputs, pc]
  obtain ⟨setupEvents, setupS, setupT, setupCost⟩ := matchedFragment (updateFetch root) left.setup right.setup
    (slow_setup_observed liveS liveT gatePC)
  have readyS := slow_ready_from left.copyInputs
  have readyT := slow_ready_from right.copyInputs
  have copyPC := readyS.2.1.trans ((congrArg (· + 15#64) pc).trans readyT.2.1.symm)
  have sourceS := readyS.2.2.2 .rbp (by decide) (by decide)
  have sourceT := readyT.2.2.2 .rbp (by decide) (by decide)
  have source := sourceS.trans (same.source.trans sourceT.symm)
  have dest := readyS.2.2.1.trans ((congrArg (· + 72#64) same.context).trans readyT.2.2.1.symm)
  obtain ⟨_, copyEvents, copyS, copyT, copyCost⟩ := unaligned_prefix_matched left.copy right.copy
    readyS.1 readyT.1 ⟨copyPC, source, dest⟩ 128 (by decide)
  have x := slow_bytes_from left.copyInputs
  have y := slow_bytes_from right.copyInputs
  have nextPC := x.cursor.trans ((congrArg (· + (if 128 = 128 then 20#64 else 0#64)) copyPC).trans y.cursor.symm)
  obtain ⟨advanceEvents, advanceS, advanceT, advanceCost⟩ := matchedFragment (updateFetch root) left.advance right.advance
    (slow_advance_observed x.live y.live nextPC)
  have keeps {u c} (h : SlowRound root c u) (r : GPR)
      (p : r ≠ .rdi) (q : r ≠ .rcx) (ix : r ≠ .rax) (d : r ≠ .rbp) (e : r ≠ .r12) :
      (slowPrepared u).regs.get r = u.regs.get r :=
    ((slow_advance_effect (slowCopied u) (slow_bytes_from h.copyInputs).live).2.2.2.2.2 r d e).trans
      (((slow_bytes_from h.copyInputs).preserve r ix q).trans ((slow_ready_from h.copyInputs).2.2.2 r p q))
  have sp := (keeps left .rsp (by decide) (by decide) (by decide) (by decide) (by decide)).trans
    (same.stack.trans (keeps right .rsp (by decide) (by decide) (by decide) (by decide) (by decide)).symm)
  have ctx := (keeps left .rbx (by decide) (by decide) (by decide) (by decide) (by decide)).trans
    (same.context.trans (keeps right .rbx (by decide) (by decide) (by decide) (by decide) (by decide)).symm)
  obtain ⟨coreEvents, coreS, coreT, coreCost, rs, rt⟩ := BufferSite.unaligned.compression_matched left.compress right.compress sp ctx
  have retS := (BufferSite.unaligned.enter_replays left.compress.pc left.compress.live
    left.compress.args left.compress.count left.compress.call).2.2.ret
  have retT := (BufferSite.unaligned.enter_replays right.compress.pc right.compress.live
    right.compress.args right.compress.count right.compress.call).2.2.ret
  have returnPC : (slowReturned s).rip = (slowReturned t).rip :=
    (rs.cursor.trans retS).trans (rt.cursor.trans retT).symm
  obtain ⟨backEvents, backS, backT, backCost⟩ := matchedFragment (updateFetch root) left.back right.back
    (by change [( (slowReturned s).rip, slowBack, [])] = [((slowReturned t).rip, slowBack, [])]; rw [returnPC])
  change UpdateReplay root a (run slowGate s) setupEvents (slowStart s) at setupS
  change UpdateReplay root b (run slowGate t) setupEvents (slowStart t) at setupT
  have copyLS : UpdateReplay root a (slowStart s) copyEvents (slowCopied s) :=
    UpdateReplay.fromScalar (routine := .update) (updateFetch root) copyS
  have copyLT : UpdateReplay root b (slowStart t) copyEvents (slowCopied t) :=
    UpdateReplay.fromScalar (routine := .update) (updateFetch root) copyT
  change UpdateReplay root a (slowCopied s) advanceEvents (slowPrepared s) at advanceS
  change UpdateReplay root b (slowCopied t) advanceEvents (slowPrepared t) at advanceT
  change UpdateReplay root a (slowPrepared s) coreEvents (slowReturned s) at coreS
  change UpdateReplay root b (slowPrepared t) coreEvents (slowReturned t) at coreT
  change UpdateReplay root a (slowReturned s) backEvents (slowNext s) at backS
  change UpdateReplay root b (slowReturned t) backEvents (slowNext t) at backT
  have traceS := ((((gateS.append setupS).append copyLS).append advanceS).append coreS).append backS
  have traceT := ((((gateT.append setupT).append copyLT).append advanceT).append coreT).append backT
  refine ⟨_, traceS, traceT, rs, rt, ?_⟩
  simp only [List.length_append, gateCost, setupCost, advanceCost, backCost]
  have : slowGate.length + slowSetup.length + slowAdvance.length + [slowBack].length ≤ 107 := by decide +kernel
  omega

structure SlowCopyResult (s out : Cpu) : Prop where
  pc : out.rip = s.rip + 49#64
  live : out.ms = none
  source : out.regs.get .rbp = s.regs.get .rbp + 128#64
  remaining : out.regs.get .r12 = s.regs.get .r12 - 128#64
  context : out.regs.get .rbx = s.regs.get .rbx
  stack : out.regs.get .rsp = s.regs.get .rsp
  copied : ∀ i < 128, out.mem.read (s.regs.get .rbx + 72#64 + BitVec.ofNat 64 i) =
    s.mem.read (s.regs.get .rbp + BitVec.ofNat 64 i)
  outside : ∀ p, 128 ≤ (p - (s.regs.get .rbx + 72#64)).toNat → out.mem.read p = s.mem.read p

set_option maxRecDepth 8192 in
theorem slow_copy_effect_from {s} (h : SlowCopyInputs s) : SlowCopyResult s (slowPrepared s) := by
  have ready := slow_ready_from h
  have c := slow_bytes_from h
  have startMem : (slowStart s).mem = s.mem := by
    have live : (run slowGate s).ms = none := by rw [slow_gate_open_from h]; exact h.live
    have setup := (slow_setup_effect (run slowGate s) live).1
    change (slowStart s).mem = (run slowGate s).mem at setup
    rw [setup, slow_gate_open_from h]
  have p := slow_advance_effect (slowCopied s) c.live
  change (slowPrepared s).mem = _ ∧ (slowPrepared s).ms = none ∧
    (slowPrepared s).rip = _ ∧ (slowPrepared s).regs.get .rbp = _ ∧
    (slowPrepared s).regs.get .r12 = _ ∧
    (∀ r, r ≠ .rbp → r ≠ .r12 → (slowPrepared s).regs.get r = _) at p
  have source := (c.preserve .rbp (by decide) (by decide)).trans (ready.2.2.2 .rbp (by decide) (by decide))
  have remain := (c.preserve .r12 (by decide) (by decide)).trans (ready.2.2.2 .r12 (by decide) (by decide))
  have keep (r : GPR) (d : r ≠ .rbp) (n : r ≠ .r12) (u : r ≠ .rax) (v : r ≠ .rcx) (w : r ≠ .rdi) :
      (slowPrepared s).regs.get r = s.regs.get r :=
    (p.2.2.2.2.2 r d n).trans ((c.preserve r u v).trans (ready.2.2.2 r w v))
  refine ⟨?_, p.2.1, p.2.2.2.1.trans (congrArg (· + 128#64) source),
    p.2.2.2.2.1.trans (congrArg (· - 128#64) remain),
    keep .rbx (by decide) (by decide) (by decide) (by decide) (by decide),
    keep .rsp (by decide) (by decide) (by decide) (by decide) (by decide), ?_, ?_⟩
  · rw [p.2.2.1, c.cursor, ready.2.1]
    simp only [BitVec.add_assoc]
    rfl
  · intro i bound
    have hi := c.copied i bound
    rw [ready.2.2.1, ready.2.2.2 .rbp (by decide) (by decide), startMem] at hi
    rwa [p.1]
  · intro addr outside
    have hi := c.outside addr
    rw [ready.2.2.1, startMem] at hi
    rw [p.1]
    exact hi outside

theorem slow_copy_effect {s root a} (h : SlowRound root a s) : SlowCopyResult s (slowPrepared s) :=
  slow_copy_effect_from h.copyInputs

structure SlowControlResult (s out : Cpu) : Prop where
  pc : out.rip = s.rip
  live : out.ms = none
  source : out.regs.get .rbp = s.regs.get .rbp + 128#64
  remaining : out.regs.get .r12 = s.regs.get .r12 - 128#64
  context : out.regs.get .rbx = s.regs.get .rbx
  stack : out.regs.get .rsp = s.regs.get .rsp
  memory : out.mem = (slowReturned s).mem

private theorem slow_back_run (u : Cpu) : run [slowBack] u = step slowBack u := rfl

private theorem replace_cursor_projection {K : Type} {u v : Cpu} {pc : Val} (f : Cpu → K)
    (ignored : ∀ a : Cpu, ∀ p : Val, f {a with rip := p} = f a)
    (h : u = {v with rip := pc}) : f u = f v :=
  (congrArg f h).trans (ignored v pc)

set_option maxRecDepth 8192 in
theorem slow_control_effect {s root rights} (h : SlowRound root rights s) :
    SlowControlResult s (slowNext s) := by
  have copy := slow_copy_effect h
  have site := (BufferSite.unaligned.enter_replays h.compress.pc h.compress.live
    h.compress.args h.compress.count h.compress.call).2.2
  have core : CompressorResult (slowEntered s) (slowReturned s)
      (argumentBlocks (snapshot (slowEntered s) 1#64)) := h.compress.core.result
  have back : slowNext s = {slowReturned s with rip := (slowReturned s).rip - 72#64} := by
    unfold slowNext
    rw [slow_back_run]
    exact slow_back_effect _ core.live h.canonicalBack
  have save (i : Fin 6) :
      (slowReturned s).regs.get (Crypto.X86_64.savedReg i) =
        (slowPrepared s).regs.get (Crypto.X86_64.savedReg i) :=
    (core.saved i).trans (BufferSite.unaligned.saved_on_entry h.compress.live h.compress.call _
      (by fin_cases i <;> decide) (by fin_cases i <;> decide)
      (by fin_cases i <;> decide) (by fin_cases i <;> decide))
  have pc : (slowReturned s).rip = root + 176#64 + 303#64 := core.cursor.trans site.ret
  have sp : (slowReturned s).regs.get .rsp = s.regs.get .rsp := by
    have enterStack : (slowEntered s).regs.get .rsp = (slowPrepared s).regs.get .rsp - 8#64 := site.stack
    rw [core.stack, enterStack, copy.stack]
    bv_decide
  have loopPC : (slowReturned s).rip - 72#64 = s.rip := by
    rw [pc, h.pc]
    bv_decide
  have reg (r : GPR) : (slowNext s).regs.get r = (slowReturned s).regs.get r :=
    replace_cursor_projection (fun u : Cpu => u.regs.get r) (fun _ _ => rfl) back
  have source : (slowReturned s).regs.get .rbp = (slowPrepared s).regs.get .rbp := save 1
  have remaining : (slowReturned s).regs.get .r12 = (slowPrepared s).regs.get .r12 := save 2
  have context : (slowReturned s).regs.get .rbx = (slowPrepared s).regs.get .rbx := save 0
  have live := replace_cursor_projection Cpu.ms (fun _ _ => rfl) back
  have sameMem := replace_cursor_projection Cpu.mem (fun _ _ => rfl) back
  refine ⟨(congrArg Cpu.rip back).trans loopPC, live.trans core.live,
    (reg .rbp).trans (source.trans copy.source), (reg .r12).trans (remaining.trans copy.remaining),
    (reg .rbx).trans (context.trans copy.context), (reg .rsp).trans sp, sameMem⟩

def slowRounds (s : Cpu) : Nat → Cpu
  | 0 => s
  | n + 1 => slowNext (slowRounds s n)

theorem slow_rounds_matched {root a b s t} (same : SlowPublic s t) (n : Nat)
    (left : ∀ i < n, SlowRound root a (slowRounds s i))
    (right : ∀ i < n, SlowRound root b (slowRounds t i)) :
    ∃ events, UpdateReplay root a s events (slowRounds s n) ∧
      UpdateReplay root b t events (slowRounds t n) ∧ SlowPublic (slowRounds s n) (slowRounds t n) ∧ events.length ≤ 12200 * n := by
  induction n with
  | zero => exact ⟨[], .nil _, .nil _, same, by simp⟩
  | succ n ih =>
    obtain ⟨_, prefixS, prefixT, both, prefixCost⟩ := ih (fun i b => left i (by omega)) (fun i b => right i (by omega))
    have ls := left n (by omega)
    have lt := right n (by omega)
    obtain ⟨_, nextS, nextT, _, _, nextCost⟩ := slow_round_matched ls lt both
    have sfx := slow_control_effect ls
    have tfx := slow_control_effect lt
    refine ⟨_, prefixS.append nextS, prefixT.append nextT,
      ⟨sfx.source.trans ((congrArg (· + 128#64) both.source).trans tfx.source.symm),
        sfx.context.trans (both.context.trans tfx.context.symm),
        sfx.stack.trans (both.stack.trans tfx.stack.symm)⟩, ?_⟩
    simp only [List.length_append]
    omega

theorem slow_rounds_controls {root rights s} (n : Nat)
    (admit : ∀ i < n, SlowRound root rights (slowRounds s i)) :
    let out := slowRounds s n
    out.regs.get .rbp = s.regs.get .rbp + BitVec.ofNat 64 (128 * n) ∧
      (out.regs.get .r12).toNat = (s.regs.get .r12).toNat - 128 * n ∧
      out.regs.get .rbx = s.regs.get .rbx ∧ out.regs.get .rsp = s.regs.get .rsp ∧
      out.rip = s.rip ∧ 128 * n ≤ (s.regs.get .r12).toNat := by
  induction n with
  | zero => simp [slowRounds]
  | succ n ih =>
    have g := admit n (by omega)
    obtain ⟨ptr, remaining, thread, stack, cursor, bound⟩ := ih (fun i b => admit i (by omega))
    have effect := slow_control_effect g
    have enough := g.enough
    rw [remaining] at enough
    refine ⟨?_, ?_, effect.context.trans thread, effect.stack.trans stack, effect.pc.trans cursor, by omega⟩
    · change (slowNext (slowRounds s n)).regs.get .rbp = _
      rw [effect.source, ptr, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 1
    · change ((slowNext (slowRounds s n)).regs.get .r12).toNat = _
      rw [effect.remaining, BitVec.toNat_sub_of_le (by exact g.enough), remaining]
      change (s.regs.get .r12).toNat - 128 * n - 128 = _
      omega

theorem slow_gate_tail {s root} (running : s.ms = none) (h : s.rip = root + 176#64 + 231#64)
    (fit : (s.regs.get .r12).toNat < 128) (can : canonical (s.rip - 53#64) = true) :
    let tail := run slowGate s
    tail.rip = root + 176#64 + 178#64 ∧ tail.regs = s.regs ∧ tail.mem = s.mem ∧ tail.ms = none := by
  dsimp only
  rw [slow_gate_effect s running can, if_pos fit]
  refine ⟨?_, rfl, rfl, running⟩
  rw [h]
  bv_decide

end Crypto.SHA512Update.X86_64
