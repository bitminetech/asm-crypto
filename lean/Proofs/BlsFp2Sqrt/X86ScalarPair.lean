import Proofs.BlsFp2Sqrt.X86AdditionRun

namespace Crypto.BlsFp2Sqrt.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFpNeg (Words modulus)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.BlsFpMul.X86_64 (PublicPointers)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

structure AtCall {base : Val} (c : Invocation base) (i : Site) (s : Cpu) : Prop where
  pc : s.rip = base + BitVec.ofNat 64 (site i).start
  live : s.ms = none
  pointers : Pointers c s
  context : Context c s

theorem invoke_run {base : Val} {c : Invocation base} {i : Site} {s : Cpu} (atCall : AtCall c i s) :
    LinkedReplay (family base) c.authority s (callTrace i s) (entered i s) ∧
      Context c (entered i s) ∧ Entered c i s (entered i s) := by
  have mapped : Crypto.X86_64.FieldReplay.loaded instructionBytes base s :=
    loaded_wrapper_view (atCall.context.loaded .wrapper)
  have path := prepare_run c i mapped atCall.live atCall.pc atCall.pointers
  exact ⟨path, atCall.context.advance path, enter_effect c i s atCall.live atCall.pc atCall.pointers⟩

theorem operand_public {base : Val} {c d : Invocation base} (pub : SamePublic c d) (ptr : Pointer) :
    operandArea base c.cpu ptr = operandArea base d.cpu ptr := by
  cases ptr with
  | work j => simp only [operandArea, slot, frame, pub.stack]
  | input j =>
    have same : c.cpu.regs.get .rdi = d.cpu.regs.get .rdi := pub.input
    simp only [operandArea, coefficient, inputArea, same]
  | sqrtExponent => rfl

private theorem common_pointers {base : Val} {c d : Invocation base} (pub : SamePublic c d)
    {i : Site} {s t a b : Cpu} (kind : scalarSites i) (one : Entered c i s a) (two : Entered d i t b) :
    PublicPointers a b := by
  have pa := scalar_at one kind
  have pb := scalar_at two kind
  have dst : slot c.cpu (destination i) = slot d.cpu (destination i) := operand_public pub (.work (destination i))
  have rhs : rightArea base c.cpu i = rightArea base d.cpu i := by
    unfold rightArea
    split
    · rfl
    · exact operand_public pub _
  refine ⟨?_, pa.dst.trans ((congrArg Region.base dst).trans pb.dst.symm),
    pa.lhs.trans ((congrArg Region.base (operand_public pub _)).trans pb.lhs.symm),
    pa.rhs.trans ((congrArg Region.base rhs).trans pb.rhs.symm)⟩
  rw [one.stack, two.stack, work_address, work_address, pub.stack]

private theorem multiply_observe_length (ops : List Instr) (s : Cpu) :
    (BlsFpMul.X86_64.observe ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons _ tail ih => simp only [BlsFpMul.X86_64.observe,List.length_cons,ih]

theorem paired_multiply {base : Val} {c d : Invocation base} (pub : SamePublic c d)
    {i : Site} {s t : Cpu} (kind : (site i).routine = .multiply) (one : AtCall c i s) (two : AtCall d i t)
    (rightS : (BlsFpMul.X86_64.readLimbs (entered i s).mem ((entered i s).regs.get .rdx)).value < modulus)
    (rightT : (BlsFpMul.X86_64.readLimbs (entered i t).mem ((entered i t).regs.get .rdx)).value < modulus) :
    let x := execute BlsFpMul.X86_64.code (entered i s)
    let y := execute BlsFpMul.X86_64.code (entered i t)
    ∃ events a b, events.length ≤ 2000 ∧ LinkedReplay (family base) c.authority s events x ∧
      LinkedReplay (family base) d.authority t events y ∧ Context c x ∧ Context d y ∧
      BlsFpMul.X86_64.NativeResult (entered i s) x a ∧ BlsFpMul.X86_64.NativeResult (entered i t) y b := by
  obtain ⟨leadS, ctxS, regsS⟩ := invoke_run one
  obtain ⟨leadT, ctxT, regsT⟩ := invoke_run two
  have a := multiply_inputs kind regsS ctxS rightS
  have b := multiply_inputs kind regsT ctxT rightT
  have publicPC := call_trace_public pub i one.live two.live one.pc two.pc one.pointers two.pointers
  have publicChild := BlsFpMul.X86_64.public_trace a b (common_pointers pub (.inl kind) regsS regsT)
  obtain ⟨sa, answerS, pathS, serialS, traceS⟩ := multiply_run kind regsS ctxS a
  obtain ⟨sb, answerT, pathT, serialT, traceT⟩ := multiply_run kind regsT ctxT b
  have together := traceS.trans (publicChild.trans traceT.symm)
  rw [← publicPC] at leadT
  rw [← together] at pathT
  have small : (callTrace i s ++ sa).length ≤ 2000 := by
    rw [List.length_append,traceS,multiply_observe_length]
    have mul : BlsFpMul.X86_64.code.length ≤ 1990 := by decide +kernel
    have caller := call_trace_bound i s
    omega
  exact ⟨_, answerS, answerT, small, leadS.append pathS, leadT.append pathT,
    ctxS.advance pathS, ctxT.advance pathT, serialS, serialT⟩

theorem paired_addition {base : Val} {c d : Invocation base} (pub : SamePublic c d)
    {i : Site} {s t : Cpu} (kind : (site i).routine = .addition) (one : AtCall c i s) (two : AtCall d i t)
    (leftS : (memoryWords (entered i s) ((entered i s).regs.get .rsi)).value < modulus)
    (rightS : (memoryWords (entered i s) ((entered i s).regs.get .rdx)).value < modulus)
    (leftT : (memoryWords (entered i t) ((entered i t).regs.get .rsi)).value < modulus)
    (rightT : (memoryWords (entered i t) ((entered i t).regs.get .rdx)).value < modulus) :
    let x := execute BlsFpAdd.X86_64.code (entered i s)
    let y := execute BlsFpAdd.X86_64.code (entered i t)
    ∃ events, events.length ≤ 2000 ∧ LinkedReplay (family base) c.authority s events x ∧
      LinkedReplay (family base) d.authority t events y ∧ Context c x ∧ Context d y ∧
      Nonempty (BlsFp2Square.X86_64.ScalarResult .add (entered i s) x) ∧
      Nonempty (BlsFp2Square.X86_64.ScalarResult .add (entered i t) y) ∧
      BlsFp2Mul.X86_64.CapturedRegisters (entered i s) x ∧ BlsFp2Mul.X86_64.CapturedRegisters (entered i t) y := by
  obtain ⟨leadS, ctxS, regsS⟩ := invoke_run one
  obtain ⟨leadT, ctxT, regsT⟩ := invoke_run two
  have a := addition_boundary kind regsS ctxS leftS rightS
  have b := addition_boundary kind regsT ctxT leftT rightT
  obtain ⟨sa, pathS, rawS, valueS, regsX⟩ := addition_run kind regsS ctxS a
  obtain ⟨sb, pathT, rawT, valueT, regsY⟩ := addition_run kind regsT ctxT b
  have publicPC := call_trace_public pub i one.live two.live one.pc two.pc one.pointers two.pointers
  have p := common_pointers pub (.inr kind) regsS regsT
  have pcS : (entered i s).rip = additionAt base := by rw [regsS.target, kind]; rfl
  have pcT : (entered i t).rip = additionAt base := by rw [regsT.target, kind]; rfl
  have same : BlsFpAdd.X86_64.SameAddress (entered i s) (entered i t) 0 :=
    ⟨pcS.trans pcT.symm, fun _ => ⟨p.left, p.right⟩, p.result, p.stack⟩
  have publicChild := BlsFpAdd.X86_64.public_trace rawS rawT same pcS
  rw [← publicPC] at leadT
  rw [← publicChild] at pathT
  have small : (callTrace i s ++ sa).length ≤ 2000 := by
    rw [List.length_append,rawS.event_count]
    have add : BlsFpAdd.X86_64.code.length ≤ 1990 := by decide +kernel
    have caller := call_trace_bound i s
    omega
  exact ⟨_, small, leadS.append pathS, leadT.append pathT, ctxS.advance pathS, ctxT.advance pathT,
    valueS, valueT, regsX, regsY⟩

end Crypto.BlsFp2Sqrt.X86_64
