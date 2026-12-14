import Proofs.BlsFp2Sqrt.X86DeltaStage

namespace Crypto.BlsFp2Sqrt.X86_64

variable [build : SqrtBuild]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFp6Mul (fromFp toFp)
open EthLib.Cryptography.Bls (Fp)

def candidate (s : Cpu) : Fp := BlsFp2Sqrt.power (deltaInput s)
def swapRoot (s : Cpu) : Bool := !((candidate s * candidate s).beq (deltaInput s))

structure CandidateComputed {base : Val} (c : Invocation base) (s : Cpu) : Prop where
  pc : s.rip = base+378#64
  live : s.ms = none
  context : Context c s
  pointers : Pointers c s
  input : BodyMemory c s
  tag : Value.trunc .b (s.regs.get .r12) = normTag c.cpu
  delta : workspace c.cpu s 1 = fromFp (deltaInput c.cpu)
  root : workspace c.cpu s 2 = fromFp (candidate c.cpu)
  square : workspace c.cpu s 0 = fromFp (candidate c.cpu * candidate c.cpu)

set_option maxRecDepth 18000 in
theorem candidate_pair {base : Val} {c d : Invocation base} (pub : SamePublic c d) {s t : Cpu}
    (a : DeltaReady c s) (b : DeltaReady d t) :
    ∃ x y events, events.length ≤ 503000 ∧ LinkedReplay (family base) c.authority s events x ∧ LinkedReplay (family base) d.authority t events y ∧
      CandidateComputed c x ∧ CandidateComputed d y := by
  obtain ⟨s1,t1,pow,count1,pathS,pathT,vS,vT⟩ :=
    power_stage pub (.inr ⟨rfl,rfl⟩) a.ready b.ready (reduced a.numeric) (reduced b.numeric)
  have pow_value {k : Invocation base} {before after : Cpu} (delta : DeltaReady k before)
      (facts : PowerUpdated k 7 2 before after) :
      workspace k.cpu after 2 = fromFp (candidate k.cpu) := by
    rw [facts.value, delta.numeric, roundtrip]
    rfl
  have rS := pow_value a vS
  have rT := pow_value b vT
  have nextS : AtCall c 8 s1 := ⟨vS.pc,vS.live,vS.pointers,vS.context⟩
  have nextT : AtCall d 8 t1 := ⟨vT.pc,vT.live,vT.pointers,vT.context⟩
  have rightS : scalarRight c 8 s1 < BlsFpNeg.modulus := reduced rS
  have rightT : scalarRight d 8 t1 < BlsFpNeg.modulus := reduced rT
  obtain ⟨x,y,sq,count2,sqS,sqT,zS,zT⟩ := multiply_wrapper pub rfl nextS nextT rightS rightT
  have finish {k : Invocation base} {before middle after : Cpu} (h : DeltaReady k before)
      (f : PowerUpdated k 7 2 before middle)
      (z : ScalarUpdated k 8 middle after (BlsFpMul.referenceValue (scalarLeft k 8 middle) (scalarRight k 8 middle))) :
      CandidateComputed k after := by
    have tag := (congrArg (Value.trunc .b) (z.firstFlag.trans f.firstFlag)).trans h.tag
    have root := pow_value h f
    have square : workspace k.cpu after 0 = BlsFpMul.referenceValue (workspace k.cpu middle 2) (workspace k.cpu middle 2) :=
      z.result
    rw [root, mul_value] at square
    exact ⟨z.pc,z.live,z.context,z.pointers,z.input (f.input h.input),tag,
      (z.slot 1 (by decide)).trans ((f.slot 1 (by decide)).trans h.numeric),
      (z.slot 2 (by decide)).trans root, square⟩
  have small : (pow++sq).length ≤ 503000 := by
    rw [List.length_append]
    omega
  exact ⟨x,y,_,small,pathS.append sqS,pathT.append sqT,finish a vS zS,finish b vT zT⟩

structure Oriented {base : Val} (c : Invocation base) (s : Cpu) : Prop where
  next : AtCall c 9 s
  input : BodyMemory c s
  tag : Value.trunc .b (s.regs.get .r12) = normTag c.cpu
  swap : Value.trunc .b (s.regs.get .r13) = if swapRoot c.cpu then 0#64 else 1#64
  root : workspace c.cpu s 2 = fromFp (candidate c.cpu)

theorem orient_pair {base : Val} {c d : Invocation base} (pub : SamePublic c d) {s t : Cpu}
    (a : CandidateComputed c s) (b : CandidateComputed d t) :
    ∃ x y events, events.length ≤ 50 ∧ LinkedReplay (family base) c.authority s events x ∧ LinkedReplay (family base) d.authority t events y ∧
      Oriented c x ∧ Oriented d y := by
  obtain ⟨u,v,head,counts,first,second,resU,resV⟩ :=
    compare_stage pub false a.pc b.pc a.live b.live a.pointers b.pointers a.context b.context
  have pcU : u.rip = base+417#64 := resU.pc
  have pcV : v.rip = base+417#64 := resV.pc
  have runU := latch_run false resU.context pcU resU.live
  have runV := latch_run false resV.context pcV resV.live
  have finish {k : Invocation base} {before cmp : Cpu} (premise : CandidateComputed k before)
      (res : ComparedStage k false before cmp) : Oriented k (latch false cmp) := by
    have vals := latch_values false cmp res.live
    have kept := vals.mem.trans res.mem
    have pc : (latch false cmp).rip = base+BitVec.ofNat 64 (site 9).start := by
      rw [vals.pc,res.pc,BitVec.add_assoc]
      rfl
    have ptr : Pointers k (latch false cmp) :=
      ⟨(vals.saved _ (by decide)).trans res.pointers.work,(vals.saved _ (by decide)).trans res.pointers.input,
        (vals.saved _ (by decide)).trans res.pointers.output,(vals.saved _ (by decide)).trans res.pointers.exponent⟩
    have eq := res.equal
    change cmp.regs.get .rax = 0#64 ↔ workspace k.cpu before 0 = workspace k.cpu before 1 at eq
    rw [premise.square,premise.delta,equal_value] at eq
    have value := vals.tag
    change Value.trunc .b ((latch false cmp).regs.get .r13) = _ at value
    have firstTag := (congrArg (Value.trunc .b) ((vals.saved .r12 (by decide)).trans
      (res.saved .r12 (by decide) (by decide) (by decide) (by decide) (by decide)))).trans premise.tag
    refine ⟨⟨pc,vals.live,ptr,res.context.advance (latch_run false res.context res.pc res.live)⟩,
      ⟨fun p held => (congrArg (fun m : Mem => m.read p) kept).trans (premise.input.input p held),
        fun p child slots => (congrArg (fun m : Mem => m.read p) kept).trans (premise.input.frame p child slots)⟩,
      firstTag, ?_, ?_⟩
    · rw [value,swapRoot]
      by_cases h : cmp.regs.get .rax = 0#64
      · have matched := eq.mp h
        simp [h,matched]
      · have unmatched : (candidate k.cpu*candidate k.cpu).beq (deltaInput k.cpu) = false :=
          Bool.eq_false_iff.mpr (fun x => h (eq.mpr x))
        simp [h,unmatched]
    · rw [workspace,kept]
      exact premise.root
  have same := pcU.trans pcV.symm
  rw [← same] at runV
  have small : (head ++ setupTrace u.rip [squareTest, setSquare .r13]).length ≤ 50 := by
    rw [List.length_append,setup_trace_length]
    change head.length+2 ≤ 50
    omega
  exact ⟨_,_,_,small,first.append runU,second.append runV,finish a resU,finish b resV⟩

end Crypto.BlsFp2Sqrt.X86_64
