import Proofs.BlsG2Add.ARMAddSub
import Proofs.BlsG2Add.ARMMul
import Proofs.BlsG2Add.ARMSquare
import Proofs.BlsFp6Mul.ARMRegisterFrame

set_option autoImplicit false

namespace Crypto.BlsG2Add.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.BlsG2Double (Callee)
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsFp6Mul.ARM64 (keepPlatform)
open Crypto.AES128CTR.ARM64 (RegisterFrame)

inductive ChildTrace (base : Word) (s t : Arm64.State) : Callee → List InstructionObservation → Prop where
  | add {events} : Replay ((Image.ofCallee .add).program base) s BlsFp2Add.ARM64.code events t →
      ChildTrace base s t .add events
  | sub {events} : Replay ((Image.ofCallee .sub).program base) s BlsFp2Sub.ARM64.code events t →
      ChildTrace base s t .sub events
  | mul {events} : Replay ((Image.ofCallee .mul).program base) s BlsFp2Mul.ARM64.code events t →
      ChildTrace base s t .mul events
  | square {events} (localCall : BlsFp2Square.ARM64.LocalInvocation (squareBase base))
      (entry : localCall.cpu = s) (run : BlsFp2Square.ARM64.CallRun (squareBase base) s events) :
      ChildTrace base s t .square events

def protectedRegister (r : Nat) : Bool := r == 18 || r == 22 || r == 23

private theorem keep_protected {s t : Arm64.State} (h : RegisterFrame keepPlatform s t) :
    RegisterFrame protectedRegister s t := by
  refine ⟨?_,h.vectors,h.fpsr,h.threadPointer⟩
  intro r held
  apply h.regs
  simp only [protectedRegister,Bool.or_eq_true,beq_iff_eq] at held
  simp only [keepPlatform,decide_eq_true_eq]
  omega

private theorem square_protected (s : Arm64.State)
    (x : (BlsFp2Square.ARM64.complete s).readReg64 .x22 = s.readReg64 .x22)
    (y : (BlsFp2Square.ARM64.complete s).readReg64 .x23 = s.readReg64 .x23) :
    RegisterFrame protectedRegister s (BlsFp2Square.ARM64.complete s) := by
  have h := BlsFp2Square.ARM64.complete_platform s
  refine ⟨?_,h.vectors,h.fpsr,h.threadPointer⟩
  intro r held
  simp only [protectedRegister,Bool.or_eq_true,beq_iff_eq] at held
  rcases held with (e | e) | e
  · rw [show r = 18#5 from BitVec.eq_of_toNat_eq e]
    exact h.regs _ (by decide)
  · rwa [show r = 22#5 from BitVec.eq_of_toNat_eq e]
  · rwa [show r = 23#5 from BitVec.eq_of_toNat_eq e]

private theorem kept_pointers {l : Layout} {s t : Arm64.State} (same : Pointers l s)
    (frame : RegisterFrame keepPlatform s t) (stack : t.sp = s.sp) : Pointers l t :=
  ⟨(frame.regs 19#5 (by decide)).trans same.first, (frame.regs 20#5 (by decide)).trans same.second,
    (frame.regs 21#5 (by decide)).trans same.dst,
    stack.trans same.work⟩

def childOutput (stage : Stage) (s : Arm64.State) : Arm64.State :=
  match stage.callee with
  | .add => BlsFp2Add.ARM64.execute s
  | .sub => BlsFp2Sub.ARM64.execute s
  | .mul => runDecoded BlsFp2Mul.ARM64.code s
  | .square => BlsFp2Square.ARM64.complete s

structure ChildResult (base : Word) (l : Layout) (stage : Stage) (start finish : Arm64.State)
    (events : List InstructionObservation) : Prop where
  path : LinkedExecution base start events finish
  effect : StageEffect l stage start.mem finish.mem
  replay : ChildTrace base start finish (stage.callee) events
  pointers : Pointers l finish
  returned : finish.pc = start.readReg64 .lr
  live : finish.status = .Running
  frame : RegisterFrame protectedRegister start finish

theorem run_child {base : Word} (c : Invocation base) {s : Arm64.State} (stage : Stage)
    (placed : ImagesLoaded base s) (ctx : Context base c.cpu s)
    (go : AtChild base (layout c.cpu) stage s)
    (left : reduced (operandValue (layout c.cpu) s.mem stage.left))
    (right : reduced (operandValue (layout c.cpu) s.mem stage.right)) :
    ∃ events, ChildResult base (layout c.cpu) stage s (childOutput stage s) events := by
  rcases stage with ⟨op, i, a, b⟩
  cases op
  · obtain ⟨events, path, effect, ret, live, sp, regs, replay⟩ := addition_execution c i a b placed ctx go left right
    exact ⟨events, path, effect, .add replay, kept_pointers go.pointers regs sp, ret, live, keep_protected regs⟩
  · obtain ⟨events, path, effect, ret, live, sp, regs, replay⟩ := subtraction_execution c i a b placed ctx go left right
    exact ⟨events, path, effect, .sub replay, kept_pointers go.pointers regs sp, ret, live, keep_protected regs⟩
  · by_cases repeated : a = b
    · subst b
      obtain ⟨events, path, effect, ret, live, pointers, x, y, replay⟩ := square_execution c i a placed ctx go left
      let localCall := square_inputs c i a placed ctx go left
      have result : ChildResult base (layout c.cpu) ⟨.mul, i, a, a⟩ s (BlsFp2Square.ARM64.complete s) events := by
        refine ⟨path, effect, ?_, pointers, ret, live, square_protected s x y⟩
        have route : ChildTrace base s (BlsFp2Square.ARM64.complete s) .square events :=
          .square localCall rfl replay
        simpa only [Stage.callee, if_pos rfl] using route
      exact ⟨events, by simpa only [childOutput, Stage.callee, if_pos rfl] using result⟩
    · obtain ⟨events, path, effect, ret, live, abi, replay⟩ := multiply_execution c i a b repeated placed ctx go left right
      have regs := Crypto.BlsFp6Mul.ARM64.ModeledCPUABI.register_frame abi
      have result : ChildResult base (layout c.cpu) ⟨.mul, i, a, b⟩ s
          (runDecoded BlsFp2Mul.ARM64.code s) events := by
        refine ⟨path, effect, ?_, kept_pointers go.pointers regs abi.stack, ret, live, keep_protected regs⟩
        simp only [Stage.callee, if_neg repeated]
        exact .mul replay
      exact ⟨events, by simpa only [childOutput, Stage.callee, if_neg repeated] using result⟩

end Crypto.BlsG2Add.ARM64
