import Proofs.BlsFp2Sqrt.X86Plain
import Proofs.BlsFp2Sqrt.X86Flags
import Proofs.BlsFp2Sqrt.X86NormCalls

namespace Crypto.BlsFp2Sqrt.X86_64

variable [build : SqrtBuild]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp6Mul (fromFp)

set_option maxRecDepth 18000

def comparePrepare (norm : Bool) : List Instr :=
  [⟨.lea .q .rcx {base := some .rsp, disp := if norm then 96#64 else 0#64}, if norm then 5 else 4⟩,
    ⟨.lea .q .rdx {base := some .rsp, disp := 48#64}, 5⟩,
    ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩, ⟨.mov .d (.reg .r9) (.imm 6#64), 6⟩]

def compareStart (norm : Bool) : Nat := if norm then 119 else 378
def compareOffset (norm : Bool) : Nat := if norm then 137 else 395
def compareLeft (norm : Bool) : Fin 4 := if norm then 2 else 0

private theorem prepare_checked (norm : Bool) : CodePacket (compareStart norm) (comparePrepare norm) := by
  cases norm <;> exact checked_packet (by first | decide +kernel | cases build with | mk adx => cases adx <;> decide +kernel)

private theorem compare_zero_rax (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s =
      {s with
        regs := s.regs.set .rax 0#64
        rip := s.rip+2#64
        flags := Flags.logic .d 0#64 s.oracle.draw.1 s.flags, oracle := s.oracle.draw.2} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.locked, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
    Value.writeView, Value.trunc, Size.mask, Size.bits]

private theorem compare_six (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .d (.reg .r9) (.imm 6#64), 6⟩ s =
      {s with regs := s.regs.set .r9 6#64, rip := s.rip+6#64} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.locked, Cpu.readOperand,
    Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.writeView, Value.trunc, Size.mask, Size.bits]

private theorem comparison_lea (s : Cpu) (r : GPR) (off : Val) (n : Nat) (active : s.ms = none) :
    step ⟨.lea .q r {base := some .rsp, disp := off}, n⟩ s =
      {s with regs := s.regs.set r (s.regs.get .rsp+off), rip := s.rip+BitVec.ofNat 64 n} := by
  simp [step, Cpu.stopped, active, Op.lockIllegal, Ea.addr, Ea.offset, Cpu.setReg, Cpu.setRip, Value.writeView_q]

private theorem compare_prepare_plain (norm : Bool) (i : Instr) (known : i ∈ comparePrepare norm) : Plain i := by
  simp only [comparePrepare, List.mem_cons, List.not_mem_nil, or_false] at known
  rcases known with rfl|rfl|rfl|rfl
  · exact fun s active => setup_effect _ s rfl active
  · exact fun s active => setup_effect _ s rfl active
  · intro s active
    rw [compare_zero_rax s active]
    exact ⟨rfl,active,rfl⟩
  · intro s active
    rw [compare_six s active]
    exact ⟨rfl,active,rfl⟩

structure ComparePrepared (norm : Bool) (s t : Cpu) : Prop where
  pc : t.rip = s.rip + BitVec.ofNat 64 (if norm then 18 else 17)
  mem : t.mem = s.mem
  live : t.ms = none
  left : t.regs.get .rcx = s.regs.get .rsp + BitVec.ofNat 64 (48 * Fin.val (compareLeft norm))
  right : t.regs.get .rdx = s.regs.get .rsp+48#64
  clear : t.regs.get .rax = 0#64
  size : t.regs.get .r9 = 6#64
  retained : ∀ r, r ≠ .rcx → r ≠ .rdx → r ≠ .rax → r ≠ .r9 → t.regs.get r = s.regs.get r

private theorem prepare_compare (norm : Bool) (s : Cpu) (live : s.ms = none) :
    ComparePrepared norm s (execute (comparePrepare norm) s) := by
  simp only [comparePrepare, execute, List.foldl_cons, List.foldl_nil]
  rw [comparison_lea _ _ _ _ live, comparison_lea _ _ _ _ (by exact live), compare_zero_rax _ (by exact live),
    compare_six _ (by exact live)]
  constructor <;>
    simp (config := {decide := true}) [Regs.get_set_same, Regs.get_set_ne, live, BitVec.add_assoc]
  · cases norm <;> rfl
  · cases norm <;> rfl
  · intro r a b c d
    simp only [Regs.get_set_ne _ _ _ _ (Ne.symm a), Regs.get_set_ne _ _ _ _ (Ne.symm b),
      Regs.get_set_ne _ _ _ _ (Ne.symm c), Regs.get_set_ne _ _ _ _ (Ne.symm d)]

private theorem compare_ready {base : Val} {c : Invocation base} {s : Cpu} (k : Bool) (before : Pointers c s)
    (pc : s.rip = base+BitVec.ofNat 64 (compareStart k)) (live : s.ms = none) :
    let p := execute (comparePrepare k) s
    p.rip = base + BitVec.ofNat 64 (compareOffset k) ∧ p.regs.get .rcx = (slot c.cpu (compareLeft k)).base ∧
      p.regs.get .rdx = (slot c.cpu 1).base := by
  have effect := prepare_compare k s live
  exact ⟨effect.pc.trans (by rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]; cases k <;> rfl),
    effect.left.trans (pointer_address before (.work (compareLeft k))),
    effect.right.trans (pointer_address before (.work 1))⟩

private theorem comparison_keeps (s : Cpu) (n : Nat) (active : s.ms = none)
    (count : s.regs.get .r9 = BitVec.ofNat 64 n) (small : n ≤ 6) (canonicalPC : canonical s.rip = true)
    (r : GPR) (a : r ≠ .rcx) (b : r ≠ .rdx) (c : r ≠ .rax) (d : r ≠ .r8) (e : r ≠ .r9) :
    (compareMany n s).regs.get r = s.regs.get r := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    let t := comparisonIteration s
    have step : CompareStep s t n := compare_iteration s ⟨n, by omega⟩ active count canonicalPC
    have value := step.stable r a b c d e
    cases n with
    | zero => exact value
    | succ n =>
      have pc : t.rip = s.rip := step.pc.trans (if_neg (Nat.succ_ne_zero n))
      exact (ih t step.live step.counter (by omega) ((congrArg canonical pc).trans canonicalPC)).trans value

structure ComparedStage {base : Val} (c : Invocation base) (k : Bool) (before after : Cpu) : Prop where
  pc : after.rip = base+BitVec.ofNat 64 (compareOffset k+22)
  live : after.ms = none
  mem : after.mem = before.mem
  context : Context c after
  pointers : Pointers c after
  equal : after.regs.get .rax = 0#64 ↔ workspace c.cpu before (compareLeft k) = workspace c.cpu before 1
  saved : ∀ r, r ≠ .rcx → r ≠ .rdx → r ≠ .rax → r ≠ .r8 → r ≠ .r9 → after.regs.get r = before.regs.get r

private theorem compare_stage_one {base : Val} {c : Invocation base} (k : Bool) {s : Cpu}
    (pc : s.rip = base+BitVec.ofNat 64 (compareStart k)) (live : s.ms = none)
    (p : Pointers c s) (ctx : Context c s) :
    let t := execute (comparePrepare k) s
    let out := compareMany 6 t
    LinkedReplay (family base) c.authority s (setupTrace s.rip (comparePrepare k) ++
      compareTrace (base+BitVec.ofNat 64 (compareOffset k)) (slot c.cpu (compareLeft k)).base (slot c.cpu 1).base 6) out ∧
    ComparedStage c k s out := by
  let t := execute (comparePrepare k) s
  let out := compareMany 6 t
  have setup := plain_run ctx (prepare_checked k) (compare_prepare_plain k) (by cases k <;> first | decide +kernel | cases build with | mk adx => cases adx <;> decide +kernel) pc live
  obtain ⟨tp, left, right⟩ := compare_ready k p pc live
  have canonicalPC : canonical t.rip = true := by
    rw [tp]
    exact ((wrapper_rights c).code _ (by cases k <;> first | decide +kernel | cases build with | mk adx => cases adx <;> decide +kernel)).1
  have prep := prepare_compare k s live
  have next := ctx.advance setup
  have site : compareOffset k = 137 ∨ compareOffset k = 395 := by cases k <;> decide
  have loop := compare_loop next _ site tp canonicalPC prep.live 6 prep.size (by decide) (compare_rights c left right)
  have kept {r : GPR} (a : r ≠ .rcx) (b : r ≠ .rdx) (cc : r ≠ .rax) (d : r ≠ .r8) (e : r ≠ .r9) :
      out.regs.get r = s.regs.get r :=
    (comparison_keeps t 6 prep.live prep.size (by decide) canonicalPC r a b cc d e).trans (prep.retained r a b cc e)
  have result := compare_many 6 t prep.live prep.size (by decide) canonicalPC
  have value := comparison_zero t prep.live canonicalPC prep.size prep.clear
  rw [left,right,prep.mem] at value
  have finished : out.rip = base+BitVec.ofNat 64 (compareOffset k+22) := by
    rw [show out.rip = _ from result.finish, if_neg (by decide : (6 : Nat) ≠ 0), tp, BitVec.add_assoc]
    exact congrArg (base + ·) (BitVec.ofNat_add (n := 64) (compareOffset k) 22).symm
  have outCtx := next.advance loop
  rw [tp, left, right] at loop
  exact ⟨setup.append loop, ⟨finished, result.live, result.memory.trans prep.mem, outCtx,
    ⟨(kept (by decide) (by decide) (by decide) (by decide) (by decide)).trans p.work,
      (kept (by decide) (by decide) (by decide) (by decide) (by decide)).trans p.input,
      (kept (by decide) (by decide) (by decide) (by decide) (by decide)).trans p.output,
      (kept (by decide) (by decide) (by decide) (by decide) (by decide)).trans p.exponent⟩,
    value, fun _ a b c d e => kept a b c d e⟩⟩

theorem compare_stage {base : Val} {c d : Invocation base} (pub : SamePublic c d) (k : Bool) {s t : Cpu}
    (pcS : s.rip = base+BitVec.ofNat 64 (compareStart k)) (pcT : t.rip = base+BitVec.ofNat 64 (compareStart k))
    (liveS : s.ms = none) (liveT : t.ms = none) (pS : Pointers c s) (pT : Pointers d t)
    (ctxS : Context c s) (ctxT : Context d t) :
    ∃ x y events, events.length ≤ 48 ∧ LinkedReplay (family base) c.authority s events x ∧
      LinkedReplay (family base) d.authority t events y ∧ ComparedStage c k s x ∧ ComparedStage d k t y := by
  obtain ⟨hs, fs⟩ := compare_stage_one k pcS liveS pS ctxS
  obtain ⟨ht, ft⟩ := compare_stage_one k pcT liveT pT ctxT
  have eq (i : Fin 4) : slot c.cpu i = slot d.cpu i := operand_public pub (.work i)
  -- Compare the public addresses and keep the computed comparison values private.
  have pc := pcS.trans pcT.symm
  rw [← pc, ← eq (compareLeft k), ← eq 1] at ht
  have small : (setupTrace s.rip (comparePrepare k) ++
      compareTrace (base+BitVec.ofNat 64 (compareOffset k)) (slot c.cpu (compareLeft k)).base (slot c.cpu 1).base 6).length ≤ 48 := by
    rw [List.length_append,setup_trace_length]
    cases k <;> change 4+42 ≤ 48 <;> decide
  exact ⟨_, _, _, small, hs, ht, fs, ft⟩

end Crypto.BlsFp2Sqrt.X86_64
