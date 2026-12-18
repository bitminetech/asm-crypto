import Proofs.BlsMiller.ARMAdd
import Proofs.BlsMiller.ARMSub
import Proofs.BlsMiller.ARMMul
import Proofs.BlsMiller.ARMSquare
import Proofs.BlsMiller.ARMNeg
import Proofs.BlsMiller.ARMScale

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 1900000
namespace Crypto.BlsMiller.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Arm64 (State)

attribute [local irreducible] runDecoded BlsFp2NegStandard.ARM64.execute

def count : BlsMiller.Op → Nat
  | .add => BlsFp2AddStandard.ARM64.stepCount
  | .sub => BlsFp2SubStandard.ARM64.stepCount
  | .mul => BlsFp2MulStandard.ARM64.code.length
  | .square => BlsFp2SquareStandard.ARM64.stepCount
  | .neg => BlsFp2NegStandard.ARM64.code.length
  | .scaleX | .scaleY => BlsFp2MulFpStandard.ARM64.stepCount

inductive Evidence (base : Word) (l : Layout) (own : Nat) (s : State) :
    Bool → Stage → Trace → Prop where
  | add {lhs rhs dest : Slot} (a : Call false base l own s ⟨.add,lhs,rhs,dest⟩)
      (route : Crypto.BlsFp2AddStandard.ARM64.Routes (add.invocation a)) :
      Evidence base l own s false ⟨.add,lhs,rhs,dest⟩ route.observations
  | sub {k : Bool} {lhs rhs dest : Slot} (a : Call k base l own s ⟨.sub,lhs,rhs,dest⟩)
      (route : Crypto.BlsFp2SubStandard.ARM64.Routes (sub.invocation a)) :
      Evidence base l own s k ⟨.sub,lhs,rhs,dest⟩ route.observations
  | mul {k : Bool} {lhs rhs dest : Slot} {es : Trace} (a : Call k base l own s ⟨.mul,lhs,rhs,dest⟩)
      (route : Replay (Crypto.BlsFp2MulStandard.ARM64.image (anchor k base .mul)) s Crypto.BlsFp2MulStandard.ARM64.code es (runDecoded Crypto.BlsFp2MulStandard.ARM64.code s)) :
      Evidence base l own s k ⟨.mul,lhs,rhs,dest⟩ es
  | square {k : Bool} {lhs rhs dest : Slot} {es : Trace} (a : Call k base l own s ⟨.square,lhs,rhs,dest⟩)
      (route : Crypto.BlsFp2SquareStandard.ARM64.CallRun (anchor k base .square) s es) :
      Evidence base l own s k ⟨.square,lhs,rhs,dest⟩ es
  | neg {k : Bool} {lhs rhs dest : Slot} {es : Trace} (a : Call k base l own s ⟨.neg,lhs,rhs,dest⟩)
      (route : Replay (program k base .neg) s Crypto.BlsFp2NegStandard.ARM64.code es (Crypto.BlsFp2NegStandard.ARM64.execute s)) :
      Evidence base l own s k ⟨.neg,lhs,rhs,dest⟩ es
  | scaleX {k : Bool} {lhs rhs dest : Slot} (a : Call k base l own s ⟨.scaleX,lhs,rhs,dest⟩)
      (route : Crypto.BlsFp2MulFpStandard.ARM64.Routes (scale.invocation (high := false) a)) :
      Evidence base l own s k ⟨.scaleX,lhs,rhs,dest⟩ route.observations
  | scaleY {k : Bool} {lhs rhs dest : Slot} (a : Call k base l own s ⟨.scaleY,lhs,rhs,dest⟩)
      (route : Crypto.BlsFp2MulFpStandard.ARM64.Routes (scale.invocation (high := true) a)) :
      Evidence base l own s k ⟨.scaleY,lhs,rhs,dest⟩ route.observations

variable {k : Bool} {base : Word} {s t : State} {l : Layout} {own : Nat}
  {stage : Stage} {es fs : Trace}

theorem Call.run (c : Call k base l own s stage) :
    ∃ es out, Returns k base l s stage es out ∧ Evidence base l own s k stage es := by
  rcases stage with ⟨op,lhs,rhs,dest⟩
  cases op with
  | add =>
    have eq := c.canAdd rfl
    subst k
    obtain ⟨r,run⟩ := add.execution c
    exact ⟨_,_,run,.add c r⟩
  | sub =>
    obtain ⟨r,run⟩ := sub.execution c
    exact ⟨_,_,run,.sub c r⟩
  | mul =>
    obtain ⟨_,run,r⟩ := multiply.execution c
    exact ⟨_,_,run,.mul c r⟩
  | square =>
    obtain ⟨_,run,r⟩ := square.execution c
    exact ⟨_,_,run,.square c r⟩
  | neg =>
    obtain ⟨_,run,r⟩ := neg.execution c
    exact ⟨_,_,run,.neg c r⟩
  | scaleX =>
    obtain ⟨r,run⟩ := scale.execution (high := false) c
    exact ⟨_,_,run,.scaleX c r⟩
  | scaleY =>
    obtain ⟨r,run⟩ := scale.execution (high := true) c
    exact ⟨_,_,run,.scaleY c r⟩

theorem Evidence.length (a : Evidence base l own s k stage es) : es.length = count stage.op := by
  cases a with
  | add _ r => exact r.count
  | sub _ r => exact r.count
  | mul _ r => exact r.event_count
  | square _ r => exact BlsFp2SquareStandard.ARM64.call_length r
  | neg _ r => exact r.event_count
  | scaleX _ r => exact r.count
  | scaleY _ r => exact r.count

private theorem called_public {s t : Arm64.State}
    (pc : s.pc = t.pc) (stack : s.sp = t.sp)
    (out : s.readReg64 .x0 = t.readReg64 .x0) (a : s.readReg64 .x1 = t.readReg64 .x1)
    (b : s.readReg64 .x2 = t.readReg64 .x2) (lr : s.readReg64 .lr = t.readReg64 .lr) :
    PublicRegisters [0,1,2,30] s t := by
  refine ⟨pc, stack, ?_⟩
  intro r member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  exacts [out, a, b, lr]

theorem Evidence.public (a : Evidence base l own s k stage es)
    (b : Evidence base l own t k stage fs) (link : s.readReg64 .lr = t.readReg64 .lr) : es = fs := by
  cases a with
  | add x r =>
    cases b with
    | add y q =>
      exact add.events x y r q link
  | sub x r =>
    cases b with
    | sub y q =>
      exact sub.events x y r q link
  | mul x r =>
    cases b with
    | mul y q =>
      exact BlsFp2MulStandard.ARM64.public_trace r q
        (called_public (x.pc.trans y.pc.symm) (x.stack.trans y.stack.symm)
          (x.first.trans y.first.symm) (x.secondArg.trans y.secondArg.symm)
          (x.output.trans y.output.symm) link)
  | square x r =>
    cases b with
    | square y q =>
      exact square.events x y r q link
  | neg x r =>
    cases b with
    | neg y q =>
      exact neg.events x y r q link
  | scaleX x r =>
    cases b with
    | scaleX y q =>
      exact scale.events (high := false) x y r q link
  | scaleY x r =>
    cases b with
    | scaleY y q =>
      exact scale.events (high := true) x y r q link

#print axioms Call.run
#print axioms Evidence.length
#print axioms Evidence.public

end Crypto.BlsMiller.ARM64
