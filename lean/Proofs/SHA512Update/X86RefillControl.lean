import Proofs.SHA512Update.X86FocusedReplay
import Proofs.SHA512Update.X86CallSites
import Proofs.SHA512Update.X86Return

namespace Crypto.SHA512Update.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.SHA512CallerRebindImage.X86_64 (update)
open Crypto.SHA512Blocks.X86_64.Caller (RepairedUpdateAccess updateFetch TailCopyInput TailCopyPlacement SeedCopyPublicMatch tailCopyPrefix_effect)
open Crypto.ChaCha20.X86_64 (below)
open Crypto.SHA512Blocks.X86_64 (argumentBlocks returned CompressorResult snapshot)

def refillCompare : Instr := ⟨.bin .cmp .q (.reg .r13) (.imm 128#64), 7⟩
def refillChoice : Instr := ⟨.jcc .b 102#64, 2⟩
def refillGate : List Instr := [refillCompare, refillChoice]

def alignmentTest : Instr := ⟨.bin .test .q (.reg .rbp) (.imm 7#64), 7⟩
def alignmentChoice : Instr := ⟨.jcc .ne 90#64, 2⟩
def alignmentGate : List Instr := [alignmentTest, alignmentChoice]

set_option maxRecDepth 8192 in
theorem refill_gates_checked :
    ((update.drop 33).take 2).mapM seedDecode = some refillGate ∧
    ((update.drop 40).take 2).mapM seedDecode = some alignmentGate := by decide +kernel

theorem refill_gate_effect (s : Cpu) (live : s.ms = none) (ret : canonical (s.rip + 111#64) = true) :
    let out := run refillGate s
    out.rip = s.rip + (if (s.regs.get .r13).toNat < 128 then 111#64 else 9#64) ∧
      out.regs = s.regs ∧ out.mem = s.mem ∧ out.ms = none := by
  let mid := step refillCompare s
  have c : mid = {s with
      rip := s.rip + 7#64
      flags := Flags.sub .q (s.regs.get .r13) 128#64 s.flags} := by
    simp [mid, refillCompare, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg,
      Cpu.setFlags, Cpu.setRip, Value.trunc_q]
  have cLive : mid.ms = none := by rw [c]; exact live
  have tgt : canonical (mid.rip + 2#64 + 102#64) = true := by
    rw [c]
    simpa only [BitVec.add_assoc] using ret
  change let out := step ⟨.jcc .b 102#64, 2⟩ mid
    out.rip = _ ∧ out.regs = _ ∧ out.mem = _ ∧ out.ms = _
  rw [step_jcc _ _ cLive (fun _ => tgt), c]
  have cf : (Flags.sub .q (s.regs.get .r13) 128#64 s.flags).cf = decide ((s.regs.get .r13).toNat < 128) :=
    below (s.regs.get .r13) 128#64 s.flags
  by_cases small : (s.regs.get .r13).toNat < 128 <;>
    simp [Cc.eval, cf, small, live, BitVec.add_assoc]

theorem alignment_gate_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 99#64) = true) :
    let out := run alignmentGate s
    out.rip = s.rip + (if s.regs.get .rbp &&& 7#64 = 0#64 then 9#64 else 99#64) ∧
      out.regs = s.regs ∧ out.mem = s.mem ∧ out.ms = none := by
  let mid := step alignmentTest s
  have c : mid = {s.undefBit.2 with
      rip := s.rip + 7#64
      flags := Flags.logic .q (s.regs.get .rbp &&& 7#64) s.undefBit.1 s.flags} := by
    simp [mid, alignmentTest, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg,
      Cpu.setFlags, Cpu.setRip, Value.trunc_q]
  have cLive : mid.ms = none := by rw [c]; exact live
  have tgt : canonical (mid.rip + 2#64 + 90#64) = true := by
    rw [c]
    simpa only [BitVec.add_assoc] using target
  change let out := step ⟨.jcc .ne 90#64, 2⟩ mid
    out.rip = _ ∧ out.regs = _ ∧ out.mem = _ ∧ out.ms = _
  rw [step_jcc _ _ cLive (fun _ => tgt), c]
  by_cases aligned : s.regs.get .rbp &&& 7#64 = 0#64 <;>
    simp [Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, Value.trunc_q, Cpu.undefBit,
      aligned, live, BitVec.add_assoc]

theorem refill_gate_matched {root a b s t}
    (left : RepairedUpdateAccess (root + 176#64) a s refillGate)
    (right : RepairedUpdateAccess (root + 176#64) b t refillGate)
    (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip) :
    ∃ events, UpdateReplay root a s events (run refillGate s) ∧
      UpdateReplay root b t events (run refillGate t) ∧ events.length = refillGate.length := by
  have obs : blockObservation refillGate s = blockObservation refillGate t := by
    simp [refillGate, refillCompare, refillChoice, blockObservation, Crypto.BlsFpNeg.X86_64.localAccesses,
      Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, step, Cpu.stopped, ls, lt,
      wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.setRip, Cpu.setFlags, pc]
  obtain ⟨es, l, r, count⟩ := matchedFragment (updateFetch root) left right obs
  exact ⟨es, l, r, count⟩

theorem alignment_gate_matched {root a b s t}
    (left : RepairedUpdateAccess (root + 176#64) a s alignmentGate)
    (right : RepairedUpdateAccess (root + 176#64) b t alignmentGate)
    (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip) :
    ∃ events, UpdateReplay root a s events (run alignmentGate s) ∧
      UpdateReplay root b t events (run alignmentGate t) ∧ events.length = alignmentGate.length := by
  have obs : blockObservation alignmentGate s = blockObservation alignmentGate t := by
    simp [alignmentGate, alignmentTest, alignmentChoice, blockObservation, Crypto.BlsFpNeg.X86_64.localAccesses,
      Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, step, Cpu.stopped, ls, lt,
      wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, pc]
  obtain ⟨es, l, r, count⟩ := matchedFragment (updateFetch root) left right obs
  exact ⟨es, l, r, count⟩

private theorem copyData_preserves {s : Cpu} (live : s.ms = none) (r : GPR)
    (a : r ≠ .rax) (b : r ≠ .rbp) (c : r ≠ .rdi) (d : r ≠ .rcx) :
    (run updateCopyData s).regs.get r = s.regs.get r := by
  simp [updateCopyData, updateCopyLoad, updateCopyStore, step, Cpu.stopped, live,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.setFlags, Cpu.writeMem,
    wellFormed2, Operand.isMem, Regs.get_set_ne, Ne.symm a, Ne.symm b, Ne.symm c, Ne.symm d]

private theorem copyIteration_preserves {s : Cpu} (live : s.ms = none) (more : s.regs.get .rcx ≠ 0#64)
    (site : canonical s.rip = true) (exit : canonical (s.rip + 22#64) = true)
    (r : GPR) (a : r ≠ .rax) (b : r ≠ .rbp) (c : r ≠ .rdi) (d : r ≠ .rcx) :
    (copyIteration s).regs.get r = s.regs.get r := by
  let mid := copyTested s
  let data := copyDataMoved s
  have tested := copyTest_effect s live exit
  have copied := updateCopy_effect mid tested.live
  have moved : data.rip + 2#64 + (-22#64) = s.rip := by
    rw [show data.rip = _ from copied.pc, show mid.rip = _ from tested.pc, if_neg more]
    simp only [BitVec.add_assoc]
    rw [show 5#64 + (15#64 + (2#64 + (-22#64))) = 0#64 from rfl, BitVec.add_zero]
  have target : canonical (data.rip + 2#64 + (-22#64)) = true := moved ▸ site
  have jmp : copyIteration s = {data with rip := s.rip} := by
    change step updateCopyJump data = _
    unfold updateCopyJump
    have dl : data.ms = none := copied.live
    rw [step_jmp_rel _ dl target]
    exact congrArg (fun p => {data with rip := p}) moved
  have projection := congrArg (fun u : Cpu => u.regs.get r) jmp
  have same : (copyIteration s).regs.get r = data.regs.get r := projection
  exact same.trans ((copyData_preserves tested.live r a b c d).trans
    (congrArg (fun regs : Regs => regs.get r) tested.registers))

theorem refill_prefix_register {s : Cpu} {n : Nat} (g : TailCopyInput s n) (k : Nat) (fit : k ≤ n)
    (r : GPR) (a : r ≠ .rax) (b : r ≠ .rbp) (c : r ≠ .rdi) (d : r ≠ .rcx) :
    (seedCopyPrefix s k).regs.get r = s.regs.get r := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let u := seedCopyPrefix s k
    have p := tailCopyPrefix_effect s g k (by omega)
    have more : u.regs.get .rcx ≠ 0#64 := by
      rw [show u.regs.get .rcx = _ from p.left]
      intro zero
      have eq := congrArg BitVec.toNat (BitVec.sub_eq_iff_eq_add.mp zero)
      simp only [BitVec.zero_add, BitVec.toNat_ofNat] at eq
      have bounded := g.bounded
      omega
    have code : canonical u.rip = true := by rw [show u.rip = _ from p.pc]; exact g.code
    have exit : canonical (u.rip + 22#64) = true := by rw [show u.rip = _ from p.pc]; exact g.exit
    exact (copyIteration_preserves p.live more code exit r a b c d).trans (ih (by omega))

def refillCopyStart (s : Cpu) := run refillSetup s
def refillCopyDone (s : Cpu) (n : Nat) := copyTested (seedCopyPrefix (refillCopyStart s) n)
def refillGateDone (s : Cpu) (n : Nat) := run refillGate (refillCopyDone s n)

def refillPrefix (s : Cpu) := run (refillSetup.take 3) s
def refillSelect : Instr := ⟨.cmov .b .q .rcx (.reg .r12), 4⟩
def refillSelected (s : Cpu) := step refillSelect (refillPrefix s)

structure RefillSetupPlacement (root : Val) (rights : Authority) (s : Cpu) : Prop where
  front : RepairedUpdateAccess (root + 176#64) rights s (refillSetup.take 3)
  select : UpdateReplay root rights (refillPrefix s) [( (refillPrefix s).rip, refillSelect, [])] (refillSelected s)
  back : RepairedUpdateAccess (root + 176#64) rights (refillSelected s) (refillSetup.drop 4)

structure RefillCopyPlacement (root : Val) (rights : Authority) (s : Cpu) (n : Nat) : Prop where
  pc : s.rip = root + 176#64 + 52#64
  live : s.ms = none
  setup : RefillSetupPlacement root rights s
  input : TailCopyInput (refillCopyStart s) n
  copy : TailCopyPlacement (root + 176#64) rights (refillCopyStart s) n
  gate : RepairedUpdateAccess (root + 176#64) rights (refillCopyDone s n) refillGate
  canonicalReturn : canonical (root + 176#64 + 211#64) = true

structure RefillCopyResult (s t : Cpu) (n : Nat) : Prop where
  take : copyAmount s = BitVec.ofNat 64 n
  source : t.regs.get .rbp = s.regs.get .rbp + BitVec.ofNat 64 n
  context : t.regs.get .rbx = s.regs.get .rbx
  remaining : t.regs.get .r12 = s.regs.get .r12 - BitVec.ofNat 64 n
  filled : t.regs.get .r13 = s.regs.get .r13 + BitVec.ofNat 64 n
  stack : t.regs.get .rsp = s.regs.get .rsp
  live : t.ms = none
  copied : ∀ i < n, t.mem.read (s.regs.get .rbx + 72#64 + s.regs.get .r13 + BitVec.ofNat 64 i) =
    s.mem.read (s.regs.get .rbp + BitVec.ofNat 64 i)
  outside : ∀ p, n ≤ (p - (s.regs.get .rbx + 72#64 + s.regs.get .r13)).toNat → t.mem.read p = s.mem.read p

set_option maxRecDepth 8192 in
theorem refill_copy_effect {s root rights n} (g : RefillCopyPlacement root rights s n) :
    RefillCopyResult s (refillCopyDone s n) n ∧ (refillCopyDone s n).rip = root + 176#64 + 100#64 := by
  let start := refillCopyStart s
  let copy := seedCopyPrefix start n
  let done := refillCopyDone s n
  have setup : RefillResult s start := refill_effect s g.live
  have xs := tailCopyPrefix_effect start g.input n (Nat.le_refl _)
  have final : Crypto.SHA512Block.X86_64.CopyTestView copy done :=
    copyTest_effect copy xs.live (by rw [show copy.rip = _ from xs.pc]; exact g.input.exit)
  have amount := setup.copy.symm.trans g.input.count
  have tied (r : GPR) : done.regs.get r = copy.regs.get r :=
    congrArg (fun rs : Regs => rs.get r) final.registers
  have saved (r : GPR) (a : r ≠ .rax) (b : r ≠ .rbp) (c : r ≠ .rdi) (d : r ≠ .rcx) :
      done.regs.get r = start.regs.get r :=
    (tied r).trans (refill_prefix_register g.input n (Nat.le_refl _) r a b c d)
  have pc : done.rip = root + 176#64 + 100#64 := by
    rw [final.pc, show copy.regs.get .rcx = _ from xs.left, BitVec.sub_self, if_pos rfl,
       show copy.rip = _ from xs.pc, show start.rip = _ from setup.cursor, g.pc]
    simp only [BitVec.add_assoc]
    rfl
  refine ⟨⟨amount, (tied .rbp).trans (xs.source.trans (congrArg (· + BitVec.ofNat 64 n) setup.source)),
    (saved .rbx (by decide) (by decide) (by decide) (by decide)).trans setup.context,
    (saved .r12 (by decide) (by decide) (by decide) (by decide)).trans
      (setup.remaining.trans (congrArg (fun x => s.regs.get .r12 - x) amount)),
    (saved .r13 (by decide) (by decide) (by decide) (by decide)).trans
      (setup.filled.trans (congrArg (fun x => s.regs.get .r13 + x) amount)),
    (tied .rsp).trans (xs.stack.trans setup.stack), final.live, ?_, ?_⟩, pc⟩
  · intro i hi
    have one := xs.copied i hi
    rw [setup.dest, setup.source, setup.memory] at one
    rw [show done.mem = copy.mem from final.memory]
    exact one
  · intro addr ha
    have same := xs.preserved addr
    rw [setup.dest, setup.memory] at same
    rw [show done.mem = copy.mem from final.memory]
    exact same ha

theorem refill_routed_effect {root rights s n} (g : RefillCopyPlacement root rights s n) :
    RefillCopyResult s (refillGateDone s n) n ∧
      (refillGateDone s n).rip = root + 176#64 +
        (if (s.regs.get .r13 + BitVec.ofNat 64 n).toNat < 128 then 211#64 else 109#64) := by
  obtain ⟨fx, pc⟩ := refill_copy_effect g
  have can : canonical ((refillCopyDone s n).rip + 111#64) = true := by
    rw [pc, BitVec.add_assoc]
    exact g.canonicalReturn
  have e := refill_gate_effect (refillCopyDone s n) fx.live can
  have regs : (refillGateDone s n).regs = (refillCopyDone s n).regs := e.2.1
  have mem : (refillGateDone s n).mem = (refillCopyDone s n).mem := e.2.2.1
  have live : (refillGateDone s n).ms = none := e.2.2.2
  have keep (r : GPR) :
      (refillGateDone s n).regs.get r = (refillCopyDone s n).regs.get r :=
    congrArg (fun rr : Regs => rr.get r) regs
  refine ⟨⟨fx.take, (keep .rbp).trans fx.source, (keep .rbx).trans fx.context,
    (keep .r12).trans fx.remaining, (keep .r13).trans fx.filled, (keep .rsp).trans fx.stack, live,
    ?_, ?_⟩, ?_⟩
  · intro i bound
    rw [mem]
    exact fx.copied i bound
  · intro p apart
    rw [mem]
    exact fx.outside p apart
  · unfold refillGateDone
    rw [e.1, fx.filled, pc, BitVec.add_assoc]
    split <;> rfl

private theorem refill_setup_pair {root a b s t}
    (left : RefillSetupPlacement root a s) (right : RefillSetupPlacement root b t)
    (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip) :
    ∃ events, UpdateReplay root a s events (refillCopyStart s) ∧
      UpdateReplay root b t events (refillCopyStart t) ∧ events.length ≤ 16 := by
  have prePC : (refillPrefix s).rip = (refillPrefix t).rip := by
    simp only [refillPrefix, compare_room s ls, compare_room t lt, pc]
  have selS : refillSelected s = run (refillSetup.take 4) s := rfl
  have selT : refillSelected t = run (refillSetup.take 4) t := rfl
  have selPC : (refillSelected s).rip = (refillSelected t).rip := by
    rw [selS, selT, select_amount s ls, select_amount t lt, pc]
  have sl : (refillSelected s).ms = none := by rw [selS, select_amount s ls]; exact ls
  have tl : (refillSelected t).ms = none := by rw [selT, select_amount t lt]; exact lt
  have pre : blockObservation (refillSetup.take 3) s = blockObservation (refillSetup.take 3) t := by
    simp (config := {decide := true}) [refillSetup, blockObservation, Crypto.BlsFpNeg.X86_64.localAccesses,
      Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, step, Cpu.stopped, ls, lt,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.setFlags, pc]
  have suf : blockObservation (refillSetup.drop 4) (refillSelected s) =
      blockObservation (refillSetup.drop 4) (refillSelected t) := by
    simp (config := {decide := true}) [refillSetup, blockObservation, Crypto.BlsFpNeg.X86_64.localAccesses,
      Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, step, Cpu.stopped, sl, tl,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.setFlags, selPC]
  obtain ⟨_, p, q, pf⟩ := matchedFragment (updateFetch root) left.front right.front pre
  obtain ⟨_, u, v, pb⟩ := matchedFragment (updateFetch root) left.back right.back suf
  have selection := right.select
  rw [← prePC] at selection
  refine ⟨_, (p.append left.select).append u, (q.append selection).append v, ?_⟩
  simp only [List.length_append, List.length_cons, List.length_nil, pf, pb]
  decide +kernel

theorem refill_routed_matched {root a b s t n}
    (left : RefillCopyPlacement root a s n) (right : RefillCopyPlacement root b t n)
    (source : s.regs.get .rbp = t.regs.get .rbp) (ctx : s.regs.get .rbx = t.regs.get .rbx)
    (fill : s.regs.get .r13 = t.regs.get .r13) :
    ∃ events, UpdateReplay root a s events (refillGateDone s n) ∧
      UpdateReplay root b t events (refillGateDone t n) ∧ events.length ≤ 16 * n + 40 := by
  have pc := left.pc.trans right.pc.symm
  obtain ⟨_, l, r, setupCost⟩ := refill_setup_pair left.setup right.setup left.live right.live pc
  have x : RefillResult s (refillCopyStart s) := refill_effect s left.live
  have y : RefillResult t (refillCopyStart t) := refill_effect t right.live
  have line := x.cursor.trans ((congrArg (· + 26#64) pc).trans y.cursor.symm)
  have src := x.source.trans (source.trans y.source.symm)
  have dst := x.dest.trans ((congrArg₂ (fun a b => a + 72#64 + b) ctx fill).trans y.dest.symm)
  obtain ⟨_, es, cs, ct, copyCost⟩ := Crypto.SHA512Blocks.X86_64.Caller.copyDone_linkedReplayPublic_count n left.copy right.copy left.input right.input ⟨line, src, dst⟩
  have ls : UpdateReplay root a (refillCopyStart s) es (refillCopyDone s n) :=
    UpdateReplay.fromScalar (routine := .update) (updateFetch root) cs
  have lt : UpdateReplay root b (refillCopyStart t) es (refillCopyDone t n) :=
    UpdateReplay.fromScalar (routine := .update) (updateFetch root) ct
  obtain ⟨sf, sp⟩ := refill_copy_effect left
  obtain ⟨tf, tp⟩ := refill_copy_effect right
  obtain ⟨_, js, jt, gateCost⟩ := refill_gate_matched left.gate right.gate sf.live tf.live (sp.trans tp.symm)
  refine ⟨_, (l.append ls).append js, (r.append lt).append jt, ?_⟩
  simp only [List.length_append, gateCost]
  have : refillGate.length ≤ 8 := by decide +kernel
  omega

def refillCompressor (s : Cpu) (n : Nat) := BufferSite.refill.enter (refillGateDone s n)
def refillResume (s : Cpu) (n : Nat) := returned 1 (refillCompressor s n)
def refillAligned (s : Cpu) (n : Nat) := run alignmentGate (refillResume s n)

structure FullRefill (root : Val) (rights : Authority) (s : Cpu) (n : Nat) : Prop where
  refill : RefillCopyPlacement root rights s n
  full : 128 ≤ (s.regs.get .r13 + BitVec.ofNat 64 n).toNat
  compressor : BufferPlacement .refill root rights (refillGateDone s n)
  route : RepairedUpdateAccess (root + 176#64) rights (refillResume s n) alignmentGate
  unalignedCanonical : canonical (root + 176#64 + 231#64) = true

structure FullRefillResult (s out : Cpu) (n : Nat) : Prop where
  source : out.regs.get .rbp = s.regs.get .rbp + BitVec.ofNat 64 n
  context : out.regs.get .rbx = s.regs.get .rbx
  remaining : out.regs.get .r12 = s.regs.get .r12 - BitVec.ofNat 64 n
  stack : out.regs.get .rsp = s.regs.get .rsp
  live : out.ms = none

theorem full_refill_resume_effect {root rights s n} (g : FullRefill root rights s n) :
    FullRefillResult s (refillResume s n) n ∧ (refillResume s n).rip = root + 176#64 + 132#64 := by
  obtain ⟨buf, _⟩ := refill_routed_effect g.refill
  let p := g.compressor
  have call : BufferEntry .refill (root + 176#64) (refillGateDone s n) (refillCompressor s n) :=
    (BufferSite.refill.enter_replays p.pc p.live p.args p.count p.call).2.2
  have core : CompressorResult (refillCompressor s n) (refillResume s n)
      (argumentBlocks (snapshot (refillCompressor s n) 1#64)) := p.core.result
  have save (i : Fin 6) :
      (refillResume s n).regs.get (Crypto.X86_64.savedReg i) =
        (refillGateDone s n).regs.get (Crypto.X86_64.savedReg i) :=
    (core.saved i).trans (BufferSite.refill.saved_on_entry p.live p.call _
      (by fin_cases i <;> decide) (by fin_cases i <;> decide)
      (by fin_cases i <;> decide) (by fin_cases i <;> decide))
  refine ⟨⟨(save 1).trans buf.source, (save 0).trans buf.context, (save 2).trans buf.remaining, ?_, core.live⟩,
    core.cursor.trans call.ret⟩
  rw [core.stack, call.stack, buf.stack]
  bv_omega

theorem full_refill_matched {root a b s t n} (left : FullRefill root a s n) (right : FullRefill root b t n)
    (source : s.regs.get .rbp = t.regs.get .rbp) (ctx : s.regs.get .rbx = t.regs.get .rbx)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (fill : s.regs.get .r13 = t.regs.get .r13) :
    ∃ events, UpdateReplay root a s events (refillAligned s n) ∧ UpdateReplay root b t events (refillAligned t n) ∧
      CompressorResult (refillCompressor s n) (refillResume s n) (argumentBlocks (snapshot (refillCompressor s n) 1#64)) ∧
      CompressorResult (refillCompressor t n) (refillResume t n) (argumentBlocks (snapshot (refillCompressor t n) 1#64)) ∧ events.length ≤ 16 * n + 10100 := by
  obtain ⟨_, bs, bt, copyCost⟩ := refill_routed_matched left.refill right.refill source ctx fill
  obtain ⟨l, _⟩ := refill_routed_effect left.refill
  obtain ⟨r, _⟩ := refill_routed_effect right.refill
  have frame := l.stack.trans (sp.trans r.stack.symm)
  have dest := l.context.trans (ctx.trans r.context.symm)
  obtain ⟨e, ls, lt, coreCost, cS, cT⟩ := BufferSite.refill.compression_matched left.compressor right.compressor frame dest
  change UpdateReplay root a (refillGateDone s n) e (refillResume s n) at ls
  change UpdateReplay root b (refillGateDone t n) e (refillResume t n) at lt
  obtain ⟨lx, lp⟩ := full_refill_resume_effect left
  obtain ⟨rx, rp⟩ := full_refill_resume_effect right
  obtain ⟨_, rs, rt, routeCost⟩ := alignment_gate_matched left.route right.route lx.live rx.live (lp.trans rp.symm)
  refine ⟨_, (bs.append ls).append rs, (bt.append lt).append rt, cS, cT, ?_⟩
  simp only [List.length_append, routeCost]
  have : alignmentGate.length ≤ 15 := by decide +kernel
  omega

theorem full_refill_route_effect {root rights s n} (g : FullRefill root rights s n) :
    FullRefillResult s (refillAligned s n) n ∧
      (refillAligned s n).rip = root + 176#64 +
        (if (s.regs.get .rbp + BitVec.ofNat 64 n) &&& 7#64 = 0#64 then 141#64 else 231#64) := by
  obtain ⟨base, pc⟩ := full_refill_resume_effect g
  have canonical : canonical ((refillResume s n).rip + 99#64) = true := by
    rw [pc, BitVec.add_assoc]
    exact g.unalignedCanonical
  have h := alignment_gate_effect (refillResume s n) base.live canonical
  have regs : (refillAligned s n).regs = (refillResume s n).regs := h.2.1
  have keep (r : GPR) : (refillAligned s n).regs.get r = (refillResume s n).regs.get r :=
    congrArg (fun rr : Regs => rr.get r) regs
  refine ⟨⟨(keep .rbp).trans base.source, (keep .rbx).trans base.context, (keep .r12).trans base.remaining,
    (keep .rsp).trans base.stack, h.2.2.2⟩, ?_⟩
  unfold refillAligned
  rw [h.1, pc, base.source, BitVec.add_assoc]
  split <;> rfl

structure PartialRefill (root : Val) (rights : Authority) (entry s : Cpu) (n : Nat) : Prop where
  refill : RefillCopyPlacement root rights s n
  underfilled : (s.regs.get .r13 + BitVec.ofNat 64 n).toNat < 128
  close : ReturnPlacement (root + 176#64) rights entry (refillGateDone s n)

theorem partial_refill_returns {root a b startS startT s t n}
    (left : PartialRefill root a startS s n) (right : PartialRefill root b startT t n)
    (source : s.regs.get .rbp = t.regs.get .rbp) (ctx : s.regs.get .rbx = t.regs.get .rbx)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (fill : s.regs.get .r13 = t.regs.get .r13) :
    let outS := finish (refillGateDone s n)
    let outT := finish (refillGateDone t n)
    ∃ events, UpdateReplay root a s events outS ∧ UpdateReplay root b t events outT ∧ events.length ≤ 16 * n + 56 ∧
      ReturnResult startS (refillGateDone s n) outS ∧ ReturnResult startT (refillGateDone t n) outT ∧
      (∀ i < n, outS.mem.read (s.regs.get .rbx + 72#64 + s.regs.get .r13 + BitVec.ofNat 64 i) =
        s.mem.read (s.regs.get .rbp + BitVec.ofNat 64 i)) ∧
      (∀ p, n ≤ (p - (s.regs.get .rbx + 72#64 + s.regs.get .r13)).toNat → outS.mem.read p = s.mem.read p) ∧
      (∀ i < n, outT.mem.read (t.regs.get .rbx + 72#64 + t.regs.get .r13 + BitVec.ofNat 64 i) =
        t.mem.read (t.regs.get .rbp + BitVec.ofNat 64 i)) ∧
      (∀ p, n ≤ (p - (t.regs.get .rbx + 72#64 + t.regs.get .r13)).toNat → outT.mem.read p = t.mem.read p) := by
  obtain ⟨_, copyS, copyT, copyCost⟩ := refill_routed_matched left.refill right.refill source ctx fill
  obtain ⟨ls, lp⟩ := refill_routed_effect left.refill
  obtain ⟨rt, rp⟩ := refill_routed_effect right.refill
  rw [if_pos left.underfilled] at lp
  rw [if_pos right.underfilled] at rp
  have frame := ls.stack.trans (sp.trans rt.stack.symm)
  obtain ⟨_, rs, tt, retCost⟩ := return_matched left.close right.close ls.live rt.live (lp.trans rp.symm) frame
  have sAbi := (return_exact left.close ls.live).2
  have tAbi := (return_exact right.close rt.live).2
  refine ⟨_, copyS.append rs, copyT.append tt, ?_, sAbi, tAbi, ?_, ?_, ?_, ?_⟩
  · simp only [List.length_append]
    omega
  · intro i hi
    rw [sAbi.memory]
    exact ls.copied i hi
  · intro p hp
    rw [sAbi.memory]
    exact ls.outside p hp
  · intro i hi
    rw [tAbi.memory]
    exact rt.copied i hi
  · intro p hp
    rw [tAbi.memory]
    exact rt.outside p hp

end Crypto.SHA512Update.X86_64
