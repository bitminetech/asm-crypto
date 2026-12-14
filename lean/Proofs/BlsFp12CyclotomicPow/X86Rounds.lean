import Proofs.BlsFp12CyclotomicPow.X86PositiveReplay
import Proofs.BlsFp12CyclotomicPow.X86RoundPublic
import Proofs.BlsFp12CyclotomicPow.X86BitTest
import Proofs.BlsFp12CyclotomicPow.X86Latch

set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option maxRecDepth 15000

namespace Crypto.BlsFp12CyclotomicPow.X86_64

variable [FeatureProfile]

open X86
open Crypto.X86_64 (Event byteView savedReg)
open Crypto.BlsFp12Mul (values fromFp12)
open Crypto.BlsFp12CyclotomicSquare (InSubgroup)

structure LoopHead (start now : Cpu) (i : Nat) : Prop where
  state : Running start now
  pc : now.rip = start.rip + 0x252#64
  index : now.regs.get .r13 = BitVec.ofNat 64 i
  value : values (byteView now.mem) (resultRegion start).base =
    fromFp12 (baseValue start ^ highBits (exponent start) (i + 1))

structure LoopDone (start now : Cpu) : Prop where
  state : Running start now
  pc : now.rip = start.rip + 0x299#64
  value : values (byteView now.mem) (resultRegion start).base =
    fromFp12 (baseValue start ^ (exponent start).toNat)

private theorem after_test {base : Val} (c : Invocation base) {s t : Cpu} {i : Fin 64}
    (initial : Running c.cpu s) (test : TestResult c.cpu s t i) : Running c.cpu t :=
  ⟨initial.context.of_mem_eq test.memory, test.live,
    ⟨(test.saved 0).trans initial.pointers.output, (test.saved 1).trans initial.pointers.operand,
      (test.saved 2).trans initial.pointers.word, test.sp.trans initial.pointers.stack⟩⟩

open Crypto.ChaCha20.X86_64 (execute)
open EthLib.Cryptography.Bls (Fp12)

def jumpAt (zero : Bool) : Nat := if zero then 0x22f else 0x27b
def jumpDest (zero : Bool) : Nat := if zero then 0x299 else 0x293
def jumpDisp (zero : Bool) : Val := if zero then 104#64 else 22#64
def jumpOp (zero : Bool) : Instr := ⟨.jmp (.rel (jumpDisp zero)),2⟩
def jumpTrace (pc : Val) (zero : Bool) : List Event :=
  [(pc + BitVec.ofNat 64 (jumpAt zero),jumpOp zero,[])]

theorem jump_run {base : Val} (c : Invocation base) (s : Cpu) (z : Bool) (ctx : Context c.cpu s)
    (live : s.ms = none) (pc : s.rip = c.cpu.rip + BitVec.ofNat 64 (jumpAt z)) :
    Path c.cpu c.authority s (jumpTrace c.cpu.rip z)
      {s with rip := c.cpu.rip + BitVec.ofNat 64 (jumpDest z)} := by
  have dec : decodeAt (jumpAt z) = some (jumpOp z) := by cases z <;> decide +kernel
  have run := step_at (ctx.placed c) live pc (by cases z <;> decide) (by cases z <;> decide +kernel)
    dec (.jump (jumpDisp z) rfl) (show observed s (jumpOp z) = some [] from rfl) (by simp)
  have dest : s.rip + 2#64 + jumpDisp z = c.cpu.rip + BitVec.ofNat 64 (jumpDest z) := by
    rw [pc,BitVec.add_assoc,BitVec.add_assoc]
    cases z <;> rfl
  have canon : canonical (s.rip + 2#64 + jumpDisp z) = true := by
    rw [dest]
    exact wrapper_canonical (ctx.placed c) _ (by cases z <;> decide +kernel)
  have done : step (jumpOp z) s = {s with rip := c.cpu.rip + BitVec.ofNat 64 (jumpDest z)} := by
    unfold jumpOp
    rw [step_jmp_rel _ live canon]
    exact congrArg (fun v => {s with rip := v}) dest
  rw [done,pc] at run
  exact .wrapper run (.nil _)

def accum (start : Cpu) (i : Nat) := baseValue start ^ highBits (exponent start) i

structure Tested (start s : Cpu) (i : Fin 64) : Prop where
  state : Running start s
  pc : s.rip = start.rip + (if (exponent start).getLsbD i.val then 0x26b#64 else 0x27d#64)
  counter : s.regs.get .r13 = BitVec.ofNat 64 i.val
  value : values (byteView s.mem) (scratch start).base = fromFp12 (accum start (i.val + 1)).cyclotomicSquare

structure Next (start s : Cpu) (i : Fin 64) : Prop where
  state : Running start s
  pc : s.rip = start.rip + 0x293#64
  counter : s.regs.get .r13 = BitVec.ofNat 64 i.val
  value : values (byteView s.mem) (resultRegion start).base = fromFp12 (accum start i.val)

def testing (start s : Cpu) := observations testArgs s ++
    [(start.rip + 0x264#64, shiftExponent, []), (start.rip + 0x267#64, lowBit, []),
     (start.rip + 0x269#64, skipMultiply, [])]

theorem tested_run {base : Val} (c : Invocation base) {s u : Cpu} {i : Fin 64}
    (sq : CallResult c.cpu s u .square i (accum c.cpu (i.val + 1)).cyclotomicSquare) :
    Path c.cpu c.authority u (testing c.cpu u) (execute bitTest u) ∧ Tested c.cpu (execute bitTest u) i := by
  obtain ⟨p1,view⟩ := test_run c u i (sq.state.context.placed c) sq.pc sq.state.live sq.count sq.state.pointers.word
  refine ⟨p1,after_test c sq.state view,view.pc,(view.saved 3).trans sq.count,?_⟩
  rw [view.memory]
  exact sq.result

theorem tested_copy {base : Val} (c : Invocation base) {s : Cpu} {i : Fin 64}
    (h : Tested c.cpu s i) (bit : (exponent c.cpu).getLsbD i.val = false) :
    ∃ out, Path c.cpu c.authority s (copyTrace c.cpu true) out ∧ Next c.cpu out i := by
  have pc := h.pc
  rw [bit] at pc
  obtain ⟨out,run,state,last,count,value⟩ := copy_run c s h.state true pc
  have correct := round_correct (baseValue c.cpu) c.subgroup (exponent c.cpu) i.val
  rw [bit] at correct
  refine ⟨out,run,state,last,count.trans h.counter,value.trans (h.value.trans ?_)⟩
  exact congrArg fromFp12 correct

theorem Tested.mul {start s : Cpu} {i : Fin 64} (h : Tested start s i)
    (bit : (exponent start).getLsbD i.val = true) :
    BeforeCall start s .multiply i (accum start (i.val + 1)).cyclotomicSquare := by
  have pc := h.pc
  rw [bit] at pc
  exact ⟨h.state,pc,h.counter,h.value⟩

theorem after_mul {base : Val} (c : Invocation base) {s t : Cpu} {i : Fin 64}
    (h : CallResult c.cpu s t .multiply i ((accum c.cpu (i.val + 1)).cyclotomicSquare * baseValue c.cpu))
    (bit : (exponent c.cpu).getLsbD i.val = true) :
    ∃ out, Path c.cpu c.authority t (jumpTrace c.cpu.rip false) out ∧ Next c.cpu out i := by
  have run := jump_run c t false h.state.context h.state.live h.pc
  have correct := round_correct (baseValue c.cpu) c.subgroup (exponent c.cpu) i.val
  rw [bit] at correct
  have p := h.state.pointers
  exact ⟨_,run,⟨h.state.context.of_mem_eq rfl,h.state.live,p.output,p.operand,p.word,p.stack⟩,
    rfl,h.count,h.result.trans (congrArg fromFp12 correct)⟩

def latchEvents (pc : Val) (initial : Bool) : List Event :=
  [(pc + BitVec.ofNat 64 (latchOffset initial), decrement, []),
   (pc + BitVec.ofNat 64 (latchOffset initial + 4), latchInstruction initial, [])]

def Finished (start s : Cpu) (i : Fin 64) :=
  (i.val = 0 → LoopDone start s) ∧ (∀ j, i.val = j + 1 → LoopHead start s j)

theorem finish_round {base : Val} (c : Invocation base) {next : Cpu} {i : Fin 64} (h : Next c.cpu next i) :
    ∃ out, Path c.cpu c.authority next (latchEvents c.cpu.rip false) out ∧ Finished c.cpu out i := by
  obtain ⟨p3, latch⟩ := latch_run c next i false h.state h.pc h.counter
  let out := execute (latchCode false) next
  have val : values (byteView out.mem) (resultRegion c.cpu).base = fromFp12 (accum c.cpu i.val) := by
    rw [latch.memory]
    exact h.value
  refine ⟨out,p3,?_,?_⟩
  · intro zero
    refine ⟨latch.state, by simpa [exitOrLoop, zero] using latch.pc, ?_⟩
    rw [val, accum, zero, prefix_zero]
  · intro j hj
    have positive : i.val ≠ 0 := by omega
    refine ⟨latch.state, by simpa [exitOrLoop, positive] using latch.pc, ?_, by simpa only [hj] using val⟩
    rw [latch.counter, hj, BitVec.ofNat_add]
    bv_omega


def productBound := 4 + Child.multiply.limit + 1 + 361
def roundBound := (4 + Child.square.limit) + (5 + (productBound + 2))

theorem paired_bit {x y : Val} (a : Invocation x) (b : Invocation y) (same : SamePublic a.cpu b.cpu)
    {s t : Cpu} {i : Fin 64} (hl : Tested a.cpu s i) (hr : Tested b.cpu t i) :
    ∃ u v events, events.length ≤ productBound ∧ Path a.cpu a.authority s events u ∧
      Path b.cpu b.authority t events v ∧ Next a.cpu u i ∧ Next b.cpu v i := by
  have eq := congrArg (fun v : Val => v.getLsbD i.val) same.exponentValue
  cases bit : (exponent a.cpu).getLsbD i.val with
  | false =>
    obtain ⟨u,lp,l⟩ := tested_copy a hl bit
    obtain ⟨v,rp,r⟩ := tested_copy b hr (eq.symm.trans bit)
    rw [← copyTrace_public same] at rp
    exact ⟨_,_,_,by rw [copyTrace_length]; exact Nat.le_add_left _ _,lp,rp,l,r⟩
  | true =>
    have bit' := eq.symm.trans bit
    obtain ⟨u,v,e,bound,lp,rp,l,r⟩ := call_pair a b same (hl.mul bit) (hr.mul bit')
    obtain ⟨_,lu,lh⟩ := after_mul a l bit
    obtain ⟨_,rv,rh⟩ := after_mul b r bit'
    rw [← same.pc] at rv
    refine ⟨_,_,_,?_,lp.append lu,rp.append rv,lh,rh⟩
    rw [List.length_append]
    exact Nat.le_trans (Nat.add_le_add bound (show (jumpTrace a.cpu.rip false).length ≤ 1 from Nat.le_refl _))
      (Nat.le_add_right _ _)

theorem LoopHead.sq {u s : Cpu} {i : Fin 64} (h : LoopHead u s i.val) :
    BeforeCall u s .square i (accum u (i.val + 1)) := ⟨h.state,h.pc,h.index,h.value⟩

theorem paired_round {x y : Val} (a : Invocation x) (b : Invocation y) (same : SamePublic a.cpu b.cpu)
    (s t : Cpu) (i : Fin 64) (hl : LoopHead a.cpu s i.val) (hr : LoopHead b.cpu t i.val) :
    ∃ u v events, events.length ≤ roundBound ∧ Path a.cpu a.authority s events u ∧
      Path b.cpu b.authority t events v ∧ Finished a.cpu u i ∧ Finished b.cpu v i := by
  obtain ⟨l,r,e,limit,lp,rp,ls,rs⟩ := call_pair a b same hl.sq hr.sq
  obtain ⟨lt,lh⟩ := tested_run a ls
  obtain ⟨rt,rh⟩ := tested_run b rs
  have pc : l.rip = r.rip := by rw [ls.pc,rs.pc,same.pc]
  have agree : testing b.cpu r = testing a.cpu l := by
    unfold testing
    rw [test_args_public pc ls.state.live rs.state.live i i ls.count rs.count,same.pc]
  rw [agree] at rt
  obtain ⟨u,v,f,bound,lu,rv,hu,hv⟩ := paired_bit a b same lh rh
  obtain ⟨_,ll,ld⟩ := finish_round a hu
  obtain ⟨_,rr,rd⟩ := finish_round b hv
  rw [← same.pc] at rr
  refine ⟨_,_,_,?_,lp.append (lt.append (lu.append ll)),rp.append (rt.append (rv.append rr)),ld,rd⟩
  simp only [List.length_append]
  exact Nat.add_le_add limit (Nat.add_le_add (show (testing a.cpu l).length ≤ 5 from Nat.le_refl _)
    (Nat.add_le_add bound (Nat.le_refl _)))

theorem paired_low_bits {x y : Val} (a : Invocation x) (b : Invocation y) (same : SamePublic a.cpu b.cpu)
    (s t : Cpu) (i : Nat) (fits : i < 64) (hl : LoopHead a.cpu s i) (hr : LoopHead b.cpu t i) :
    ∃ u v events, Path a.cpu a.authority s events u ∧ Path b.cpu b.authority t events v ∧
      LoopDone a.cpu u ∧ LoopDone b.cpu v ∧ events.length ≤ (i + 1) * roundBound := by
  induction i generalizing s t with
  | zero =>
    obtain ⟨_,_,_,bound,lp,rp,l,r⟩ := paired_round a b same s t ⟨0,fits⟩ hl hr
    exact ⟨_,_,_,lp,rp,l.1 rfl,r.1 rfl,by rw [Nat.one_mul]; exact bound⟩
  | succ i ih =>
    obtain ⟨u,v,e,bound,lp,rp,l,r⟩ := paired_round a b same s t ⟨i+1,fits⟩ hl hr
    obtain ⟨_,_,_,ll,rr,ld,rd,limit⟩ := ih u v (by omega) (l.2 i rfl) (r.2 i rfl)
    refine ⟨_,_,_,lp.append ll,rp.append rr,ld,rd,?_⟩
    rw [List.length_append,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add limit bound

end Crypto.BlsFp12CyclotomicPow.X86_64
