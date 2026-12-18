import Proofs.BlsMiller.X86Add
import Proofs.BlsMiller.X86Sub
import Proofs.BlsMiller.X86Mul
import Proofs.BlsMiller.X86Square
import Proofs.BlsMiller.X86Neg
import Proofs.BlsMiller.X86Scale

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 1900000
namespace Crypto.BlsMiller.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
open Crypto.BlsMillerDouble.X86_64 (unary)

variable [FeatureProfile]

def count : BlsMiller.Op → Nat
  | .add => BlsFp2AddStandard.X86_64.stepCount
  | .sub => BlsFp2SubStandard.X86_64.stepCount
  | .mul => BlsFp2MulStandard.X86_64.traceCount hasADX
  | .square => BlsFp2SquareStandard.X86_64.traceCount hasADX
  | .neg => 97
  | .scaleX | .scaleY => BlsFp2MulFpStandard.X86_64.stepCount hasADX

def reloads (stage : Stage) : Prop :=
  (stage.op = .add ∨ stage.op = .square) → stage.out.bank ≠ .line

inductive Evidence (s : Cpu) (authority : Authority) : BlsMiller.Op → List Event → Prop where
  | add {base : Val} (child : BlsFp2AddStandard.X86_64.Call hasADX base) (cpu : child.cpu = s)
      {head low middle high tail : List Event} (run : BlsFp2AddStandard.X86_64.Run child head low middle high tail) :
      Evidence s authority .add (BlsFp2AddStandard.X86_64.events child head low middle high tail)
  | sub {base : Val} (child : BlsFp2SubStandard.X86_64.Call hasADX base) (cpu : child.cpu = s)
      {head low middle high tail : List Event} (run : BlsFp2SubStandard.X86_64.Run child head low middle high tail) :
      Evidence s authority .sub (BlsFp2SubStandard.X86_64.events child head low middle high tail)
  | mul {base : Val} {events : List Event} (child : BlsFp2MulStandard.X86_64.Invocation hasADX base)
      (cpu : child.cpu = s) (seen : BlsFp2MulStandard.X86_64.CallObservation hasADX s child.authority events) :
      Evidence s authority .mul events
  | square {base : Val} {events : List Event} (child : BlsFp2SquareStandard.X86_64.Invocation hasADX base)
      (cpu : child.cpu = s) (seen : BlsFp2SquareStandard.X86_64.CallObservation hasADX s child.authority events) :
      Evidence s authority .square events
  | neg {trace : BlsFp2NegStandard.X86_64.Trace} (b : BlsFp2NegStandard.X86_64.Boundary s)
      (run : BlsFp2NegStandard.X86_64.Routes s authority trace) :
      Evidence s authority .neg trace.events
  | scaleX {base : Val} (child : BlsFp2MulFpStandard.X86_64.Call hasADX base) (cpu : child.cpu = s)
      {head low middle high tail : List Event} (run : BlsFp2MulFpStandard.X86_64.Run child head low middle high tail) :
      Evidence s authority .scaleX (BlsFp2MulFpStandard.X86_64.events child head low middle high tail)
  | scaleY {base : Val} (child : BlsFp2MulFpStandard.X86_64.Call hasADX base) (cpu : child.cpu = s)
      {head low middle high tail : List Event} (run : BlsFp2MulFpStandard.X86_64.Run child head low middle high tail) :
      Evidence s authority .scaleY (BlsFp2MulFpStandard.X86_64.events child head low middle high tail)

variable {k : Bool} {start s t : Cpu} {a b : Authority} {l : Layout} {own : Nat}
  {es fs : List Event} {stage : Stage} {op : BlsMiller.Op}

theorem Call.run (c : Call k start a l own s stage) (reload : reloads stage)
    (aligned : (arithmeticPool k start .multiply).base.toNat % 8 = 0) :
    ∃ es out, Returns k start a l s stage es out ∧ Evidence s a stage.op es := by
  obtain ⟨op,lhs,rhs,dest⟩ := stage
  cases op with
  | neg =>
    obtain ⟨_,run,ret⟩ := neg.execution c
    exact ⟨_,_,ret,.neg (neg.boundary c) run⟩
  | mul =>
    obtain ⟨es,ret,obs⟩ := multiply.execution c
    exact ⟨es,_,ret,.mul (BlsFp2MulStandard.X86_64.clipped (multiply.resources c)) rfl obs⟩
  | square =>
    have ok : dest.bank ≠ .line := reload (.inr rfl)
    obtain ⟨es,ret,obs⟩ := square.execution c ok
    exact ⟨es,_,ret,.square (BlsFp2SquareStandard.X86_64.clipped (square.resources c ok)) rfl obs⟩
  | add =>
    have ok : dest.bank ≠ .line := reload (.inl rfl)
    obtain ⟨_,_,_,_,_,run,ret⟩ := add.execution c ok
    exact ⟨_,_,ret,.add (add.invocation c ok) rfl run⟩
  | sub =>
    obtain ⟨_,_,_,_,_,run,ret⟩ := subtract.execution c
    exact ⟨_,_,ret,.sub (subtract.invocation c) rfl run⟩
  | scaleX =>
    obtain ⟨_,_,_,_,_,run,ret⟩ := scale.execution (upper:=false) c aligned
    exact ⟨_,_,ret,.scaleX (scale.invocation (upper:=false) c aligned) rfl run⟩
  | scaleY =>
    obtain ⟨_,_,_,_,_,run,ret⟩ := scale.execution (upper:=true) c aligned
    exact ⟨_,_,ret,.scaleY (scale.invocation (upper:=true) c aligned) rfl run⟩

theorem Evidence.length (r : Evidence s a op es) : es.length = count op := by
  cases r with
  | add _ _ run => exact run.event_count
  | sub _ _ run => exact run.event_count
  | scaleX _ _ run => exact run.event_count
  | scaleY _ _ run => exact run.event_count
  | mul _ _ run => exact BlsFp2MulStandard.X86_64.call_length run
  | square _ _ run => exact BlsFp2SquareStandard.X86_64.call_length run
  | neg _ run => exact run.count

theorem Evidence.public (one : Evidence s a op es) (two : Evidence t b op fs)
    (pc : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp)
    (destination : s.regs.get (if unary op then .rsi else .rdx) =
      t.regs.get (if unary op then .rsi else .rdx))
    (left : s.regs.get .rdi = t.regs.get .rdi)
    (right : s.regs.get .rsi = t.regs.get .rsi)
    (link : s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp)) :
    es = fs := by
  cases one with
  | add inv hs run => cases two with
    | add other ht trace =>
      have sameBase := inv.pc.symm.trans ((congrArg Cpu.rip hs).trans (pc.trans
        ((congrArg Cpu.rip ht).symm.trans other.pc)))
      cases sameBase
      apply BlsFp2AddStandard.X86_64.paired run trace
      rw [hs, ht]
      exact ⟨stack, left, right, destination, link⟩
  | sub inv hs run => cases two with
    | sub other ht trace =>
      have sameBase := inv.pc.symm.trans ((congrArg Cpu.rip hs).trans (pc.trans
        ((congrArg Cpu.rip ht).symm.trans other.pc)))
      cases sameBase
      apply BlsFp2SubStandard.X86_64.paired run trace
      rw [hs, ht]
      exact ⟨stack, left, right, destination, link⟩
  | mul inv hs run => cases two with
    | mul other ht trace =>
      have sameBase := inv.pc.symm.trans ((congrArg Cpu.rip hs).trans (pc.trans
        ((congrArg Cpu.rip ht).symm.trans other.pc)))
      cases sameBase
      have same : BlsFp2MulStandard.X86_64.SamePublic inv.cpu other.cpu := by
        rw [hs, ht]
        exact ⟨pc, stack, destination, right, left, link⟩
      exact BlsFp2MulStandard.X86_64.public_trace inv other same (hs.symm ▸ run) (ht.symm ▸ trace)
  | square inv hs run => cases two with
    | square other ht trace =>
      have sameBase := inv.pc.symm.trans ((congrArg Cpu.rip hs).trans (pc.trans
        ((congrArg Cpu.rip ht).symm.trans other.pc)))
      cases sameBase
      have same : BlsFp2SquareStandard.X86_64.SamePublic inv.cpu other.cpu := by
        rw [hs, ht]
        exact ⟨pc, stack, destination, left, link⟩
      exact BlsFp2SquareStandard.X86_64.public_trace inv other same (hs.symm ▸ run) (ht.symm ▸ trace)
  | scaleX inv hs run => cases two with
    | scaleX other ht trace =>
      have sameBase := inv.pc.symm.trans ((congrArg Cpu.rip hs).trans (pc.trans
        ((congrArg Cpu.rip ht).symm.trans other.pc)))
      cases sameBase
      apply BlsFp2MulFpStandard.X86_64.paired run trace
      rw [hs, ht]
      exact ⟨stack, left, right, destination, link⟩
  | scaleY inv hs run => cases two with
    | scaleY other ht trace =>
      have sameBase := inv.pc.symm.trans ((congrArg Cpu.rip hs).trans (pc.trans
        ((congrArg Cpu.rip ht).symm.trans other.pc)))
      cases sameBase
      apply BlsFp2MulFpStandard.X86_64.paired run trace
      rw [hs, ht]
      exact ⟨stack, left, right, destination, link⟩
  | neg first run => cases two with
    | neg second trace =>
      exact BlsFp2NegStandard.X86_64.public_trace run trace first second
        ⟨pc,stack,destination,left,link⟩

#print axioms Call.run
#print axioms Evidence.length
#print axioms Evidence.public

end Crypto.BlsMiller.X86_64
