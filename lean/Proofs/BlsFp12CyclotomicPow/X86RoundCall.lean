import Proofs.BlsFp12CyclotomicPow.X86ChildDispatch

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.BlsFp12CyclotomicPow.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp12Mul (values element fromFp12 toFp12)
open Crypto.BlsFp12CyclotomicPow.ARM64 (values_canonical values_recover)
open EthLib.Cryptography.Bls (Fp12)

def baseValue (s : Cpu) : Fp12 := toFp12 (element (byteView s.mem) (baseRegion s).base)

def powered (s : Cpu) (a : Fp12) : Prop :=
  values (byteView s.mem) (resultRegion s).base = fromFp12 a

structure Running (start now : Cpu) : Prop where
  context : Context start now
  live : now.ms = none
  pointers : Pointers start now

structure CallResult (start s out : Cpu) (kind : Child) (i : Fin 64) (value : Fp12) : Prop where
  state : Running start out
  pc : out.rip = start.rip + BitVec.ofNat 64 kind.resume
  count : out.regs.get .r13 = BitVec.ofNat 64 i.val
  result : values (byteView out.mem) (resultRegion start).base = fromFp12 value

def Child.squareMode : Child → Bool
  | .square => true
  | .multiply => false

def Child.apply (kind : Child) (a b : Fp12) : Fp12 :=
  match kind with
  | .square => a.cyclotomicSquare
  | .multiply => a * b

def ChildTrace (k : Child) (child out : Cpu) (events : List Event) : Prop :=
  match k with
  | .square => SquareTrace child out events
  | .multiply => MultiplyTrace child out events

structure CallTrace (start before out : Cpu) (kind : Child) (events : List Event) : Prop where
  observed : ∃ (args child : Cpu) (childEvents : List Event), args = execute kind.arguments before ∧
    ChildLaunched start args child kind ∧
    (kind = .multiply → args.regs.get .rdx = (baseRegion start).base) ∧
    ChildTrace kind child out childEvents ∧
    events = observations kind.arguments before ++
      ([(args.rip, kind.site, [⟨true, (callLink start).base, 8⟩])] ++ childEvents)

theorem round_call {base : Val} (c : Invocation base) (s : Cpu) (kind : Child) (i : Fin 64) (a : Fp12)
    (ready : Running c.cpu s) (pc : s.rip = c.cpu.rip + BitVec.ofNat 64 kind.argOffset)
    (counter : s.regs.get .r13 = BitVec.ofNat 64 i.val)
    (val : values (byteView s.mem) (resultRegion c.cpu).base = fromFp12 a)
    (subgroup : kind = .square → BlsFp12CyclotomicSquare.InSubgroup a) :
    ∃ out events, Path c.cpu c.authority s events out ∧
      CallResult c.cpu s out kind i (kind.apply a (baseValue c.cpu)) ∧ CallTrace c.cpu s out kind events := by
  let args := execute kind.arguments s
  have sem : ArgsEffect s args kind.squareMode := by
    cases kind
    · exact square_effect s ready.live
    · exact multiply_effect s ready.live
  have perm : Grants c.authority kind.arguments s := by
    cases kind <;> first | exact square_grants _ _ | exact multiply_grants _ _
  have code : scalarCheck kind.argOffset kind.arguments = true := by
    cases kind
    · exact scalarFragments.2.1
    · exact scalarFragments.2.2.1
  have argRun := scalar_observations code pc perm sem.live (ready.context.placed c)
  have target : args.rip = c.cpu.rip + BitVec.ofNat 64 kind.offset :=
    sem.pc.trans (by
      rw [pc, BitVec.add_assoc]
      cases kind <;> rfl)
  have argCtx := ready.context.of_mem_eq sem.mem
  have argVal : values (byteView args.mem) (resultRegion c.cpu).base = fromFp12 a := by
    rw [sem.mem]
    exact val
  obtain ⟨launched, act⟩ := launch c args kind argCtx sem.live (sem.stack.trans ready.pointers.stack)
    target (sem.dst.trans ready.pointers.output) (sem.src.trans ready.pointers.output)
    (values_canonical _ _ _ argVal)
  let child := step kind.site args
  have leftValue : toFp12 (element (byteView child.mem) (resultRegion c.cpu).base) = a := by
    rw [act.resultValue]
    exact values_recover _ _ _ argVal
  obtain ⟨out, callEvents, childPath, result, transcript⟩ :
      ∃ out events, Path c.cpu c.authority child events out ∧
        ChildResult c.cpu child out (kind.apply a (baseValue c.cpu)) ∧ ChildTrace kind child out events := by
    cases kind with
    | square => exact square_run c child a act.loc act.facts (act.context.placed c) leftValue (subgroup rfl)
    | multiply =>
      have rhs : child.regs.get .rdx = (baseRegion c.cpu).base :=
        act.right.trans ((sem.rhs rfl).trans ready.pointers.operand)
      exact multiply_run c child a (baseValue c.cpu) act.loc act.facts rhs (act.context.baseCanonical c)
        (act.context.placed c) leftValue (congrArg toFp12 (act.context.baseValue c))
  have ctx := act.context.keep result.outside result.saveMemory
  have preserved (j : Fin 6) : out.regs.get (savedReg j) = s.regs.get (savedReg j) :=
    (result.saved j).trans ((act.saved j).trans (sem.saved j))
  have pointers : Pointers c.cpu out :=
    ⟨(preserved 0).trans ready.pointers.output, (preserved 1).trans ready.pointers.operand,
      (preserved 2).trans ready.pointers.word, result.sp⟩
  let jumpEvent : Event := (args.rip, kind.site, [⟨true, (callLink c.cpu).base, 8⟩])
  have right : kind = .multiply → args.regs.get .rdx = (baseRegion c.cpu).base := by
    intro h
    apply Eq.trans (sem.rhs (by rw [h]; rfl)) ready.pointers.operand
  have whole : Path c.cpu c.authority s (observations kind.arguments s ++ ([jumpEvent] ++ callEvents)) out :=
    .wrapper argRun (launched.append childPath)
  exact ⟨out, _, whole, ⟨⟨ctx, result.live, pointers⟩, result.returns.trans act.continuation,
    (preserved 3).trans counter, result.value⟩, ⟨⟨args, child, callEvents, rfl, act, right, transcript, rfl⟩⟩⟩

end Crypto.BlsFp12CyclotomicPow.X86_64
