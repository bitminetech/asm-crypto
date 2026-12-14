import Proofs.BlsFp2Sqrt.X86CompareStage

namespace Crypto.BlsFp2Sqrt.X86_64

variable [build : SqrtBuild]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp6Mul (fromFp)

def latchRegister (norm : Bool) : GPR := if norm then .r12 else .r13
def latchPC (norm : Bool) : Nat := if norm then 159 else 417
def latchCode (norm : Bool) : List Instr := [squareTest, setSquare (latchRegister norm)]
def latch (norm : Bool) (s : Cpu) := execute (latchCode norm) s

structure LatchEffect (norm : Bool) (s t : Cpu) : Prop where
  pc : t.rip = s.rip+7#64
  live : t.ms = none
  mem : t.mem = s.mem
  saved : ∀ r, r ≠ latchRegister norm → t.regs.get r = s.regs.get r
  tag : Value.trunc .b (t.regs.get (latchRegister norm)) = if s.regs.get .rax = 0 then 1 else 0

theorem latch_values (norm : Bool) (s : Cpu) (live : s.ms = none) : LatchEffect norm s (latch norm s) := by
  have value := equality_byte s (latchRegister norm) live
  let front := step squareTest s
  have active : front.ms = none := (congrArg Cpu.ms (square_test s live)).trans live
  refine ⟨?_, ?_, ?_, ?_, value⟩
  · change (step (setSquare (latchRegister norm)) front).rip = _
    rw [setSquare, step_setcc_reg .e _ active]
    change front.rip+4#64 = _
    rw [show front.rip = s.rip+3#64 from congrArg Cpu.rip (square_test s live), BitVec.add_assoc]
    rfl
  · change (step (setSquare (latchRegister norm)) front).ms = _
    rw [setSquare, step_setcc_reg .e _ active]
    exact active
  · change (step (setSquare (latchRegister norm)) front).mem = _
    rw [setSquare, step_setcc_reg .e _ active]
    have memory := congrArg Cpu.mem (square_test s live)
    exact memory
  · intro r different
    change (step (setSquare (latchRegister norm)) front).regs.get r = _
    rw [setSquare, step_setcc_reg .e _ active]
    rw [Regs.get_set_ne _ _ _ _ (Ne.symm different)]
    have unchanged := congrArg (fun t : Cpu => t.regs.get r) (square_test s live)
    exact unchanged

theorem latch_run {base : Val} {c : Invocation base} {s : Cpu} (norm : Bool) (ctx : Context c s)
    (pc : s.rip = base+BitVec.ofNat 64 (latchPC norm)) (live : s.ms = none) :
    LinkedReplay (family base) c.authority s (setupTrace s.rip (latchCode norm)) (latch norm s) := by
  have code : CodePacket (latchPC norm) (latchCode norm) := by
    cases norm
    · exact flag_code.2.1
    · exact flag_code.1
  have plain (i : Instr) (h : i ∈ latchCode norm) : Plain i := by
    simp only [latchCode, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl
    · intro s active
      exact ⟨rfl, (congrArg Cpu.ms (square_test s active)).trans active, congrArg Cpu.rip (square_test s active)⟩
    · intro s active
      rw [setSquare, step_setcc_reg .e _ active]
      exact ⟨rfl,active,rfl⟩
  exact plain_run ctx code plain (by cases norm <;> first | decide +kernel | cases build with | mk adx => cases adx <;> decide +kernel) pc live

def normTag (s : Cpu) : Val := if (normRoot s*normRoot s).beq (normInput s) then 1#64 else 0#64

structure NormReady {base : Val} (c : Invocation base) (s : Cpu) : Prop where
  ready : AtCall c 5 s
  root : workspace c.cpu s 0 = fromFp (normRoot c.cpu)
  input : BodyMemory c s
  tag : Value.trunc .b (s.regs.get .r12) = normTag c.cpu

theorem norm_latch_pair {base : Val} {c d : Invocation base} (pub : SamePublic c d) {s t : Cpu}
    (a : NormCalls c s) (b : NormCalls d t) :
    ∃ x y events, events.length ≤ 50 ∧ LinkedReplay (family base) c.authority s events x ∧ LinkedReplay (family base) d.authority t events y ∧
      NormReady c x ∧ NormReady d y := by
  obtain ⟨u,v,head,counts,first,second,resU,resV⟩ :=
    compare_stage pub true a.pc b.pc a.live b.live a.pointers b.pointers a.context b.context
  have pcU : u.rip = base+159#64 := resU.pc
  have pcV : v.rip = base+159#64 := resV.pc
  have runU := latch_run true resU.context pcU resU.live
  have runV := latch_run true resV.context pcV resV.live
  have finish {k : Invocation base} {before cmp : Cpu} (premise : NormCalls k before)
      (res : ComparedStage k true before cmp) : NormReady k (latch true cmp) := by
    have vals := latch_values true cmp res.live
    have kept := vals.mem.trans res.mem
    have pc : (latch true cmp).rip = base+BitVec.ofNat 64 (site 5).start := by
      rw [vals.pc, res.pc, BitVec.add_assoc]
      rfl
    have ptr : Pointers k (latch true cmp) :=
      ⟨(vals.saved _ (by decide)).trans res.pointers.work, (vals.saved _ (by decide)).trans res.pointers.input,
        (vals.saved _ (by decide)).trans res.pointers.output, (vals.saved _ (by decide)).trans res.pointers.exponent⟩
    have eq := res.equal
    change cmp.regs.get .rax = 0#64 ↔ workspace k.cpu before 2 = workspace k.cpu before 1 at eq
    rw [premise.squared,premise.norm,equal_value] at eq
    have tag := vals.tag
    change Value.trunc .b ((latch true cmp).regs.get .r12) = _ at tag
    refine ⟨⟨pc,vals.live,ptr,res.context.advance (latch_run true res.context res.pc res.live)⟩,
      ?_, ⟨fun p held => (congrArg (fun m : Mem => m.read p) kept).trans (premise.stillInput.input p held),
        fun p child slots => (congrArg (fun m : Mem => m.read p) kept).trans (premise.stillInput.frame p child slots)⟩, ?_⟩
    · rw [workspace, kept]
      exact premise.root
    · rw [tag,normTag]
      by_cases h : cmp.regs.get .rax = 0
      · rw [if_pos h,if_pos (eq.mp h)]; rfl
      · rw [if_neg h,if_neg (fun h' => h (eq.mpr h'))]; rfl
  have same := pcU.trans pcV.symm
  rw [← same] at runV
  have small : (head ++ setupTrace u.rip [squareTest, setSquare .r12]).length ≤ 50 := by
    rw [List.length_append,setup_trace_length]
    change head.length+2 ≤ 50
    omega
  exact ⟨_,_,_,small,first.append runU,second.append runV,finish a resU,finish b resV⟩

end Crypto.BlsFp2Sqrt.X86_64
