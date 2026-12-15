import Proofs.BlsG2Add.ARMAddSub
import Proofs.BlsG2Add.ARMMul
import Proofs.BlsG2Add.ARMSquare
import Proofs.BlsFp6Mul.ARMRegisterFrame

set_option autoImplicit false

namespace Crypto.BlsG2Add.ARM64

open Crypto.BlsG2Double (Callee residue pointRegion)

open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsFp6Mul.ARM64 (keepPlatform)
open Crypto.AES128CTR.ARM64 (RegisterFrame)

inductive ChildTrace (base : Word) (s t : Arm64.State) : Callee → List InstructionObservation → Prop where
  | add (call : BlsFp2AddStandard.ARM64.Call (BlsG2Double.ARM64.addBase (doubleBase base)))
      (entry : call.cpu = s) (routes : BlsFp2AddStandard.ARM64.Routes call) :
      ChildTrace base s t .add routes.observations
  | sub (call : BlsFp2SubStandard.ARM64.Call (BlsG2Double.ARM64.subBase (doubleBase base)))
      (entry : call.cpu = s) (routes : BlsFp2SubStandard.ARM64.Routes call) :
      ChildTrace base s t .sub routes.observations
  | mul {events} : Replay ((Image.child .mul).program base) s Mul.code events t →
      ChildTrace base s t .mul events
  | square {events} (localCall : BlsFp2SquareStandard.ARM64.LocalInvocation (BlsG2Double.ARM64.squareBase (doubleBase base)))
      (entry : localCall.cpu = s) (run : BlsFp2SquareStandard.ARM64.CallRun (BlsG2Double.ARM64.squareBase (doubleBase base)) s events) :
      ChildTrace base s t .square events

def protectedRegister (r : Nat) : Bool := decide (r = 18 ∨ 21 ≤ r ∧ r ≤ 28)

private theorem keep_wrapper {s t : Arm64.State} (h : RegisterFrame keepPlatform s t) :
    RegisterFrame protectedRegister s t := by
  refine ⟨?_, h.vectors, h.fpsr, h.threadPointer⟩
  intro r held
  apply h.regs r
  have bounds : r.toNat = 18 ∨ 21 ≤ r.toNat ∧ r.toNat ≤ 28 := of_decide_eq_true held
  exact decide_eq_true (show 18 ≤ r.toNat ∧ r.toNat ≤ 29 by omega)

private theorem square_preserved {base : Word}
    {c : BlsFp2SquareStandard.ARM64.LocalInvocation base} {out : Arm64.State}
    (facts : BlsFp2SquareStandard.ARM64.NativeResult c out) :
    RegisterFrame protectedRegister c.cpu out := by
  refine ⟨?_, facts.platform.vectors, facts.platform.fpsr, facts.platform.threadPointer⟩
  intro r held
  have bounds : r.toNat = 18 ∨ 21 ≤ r.toNat ∧ r.toNat ≤ 28 := of_decide_eq_true held
  rcases bounds with first | other
  · exact facts.platform.regs r (by simpa [BlsFp2SquareStandard.ARM64.keepPlatform] using first)
  · let i : Fin 12 := ⟨r.toNat - 17, by omega⟩
    have eq : Crypto.HMACSHA256.ARM64.savedRegister i.val = .gpr r := by
      unfold Crypto.HMACSHA256.ARM64.savedRegister
      have nz : i.val ≠ 0 := by dsimp [i]; omega
      have no : i.val ≠ 1 := by dsimp [i]; omega
      rw [if_neg nz, if_neg no]
      congr 1
      have same : 17 + i.val = r.toNat := by dsimp [i]; omega
      rw [same, BitVec.ofNat_toNat]
      simp
    simpa only [eq] using facts.saved i

private theorem kept_pointers {l : Layout} {s t : Arm64.State} (same : Pointers l s)
    (frame : RegisterFrame keepPlatform s t) (stack : t.sp = s.sp) : Pointers l t :=
  ⟨(frame.regs 19#5 (by decide)).trans same.first, (frame.regs 20#5 (by decide)).trans same.second,
    (frame.regs 21#5 (by decide)).trans same.dst,
    stack.trans same.work⟩

def childOutput (base : Word) (stage : Stage) (s : Arm64.State) : Arm64.State :=
  match Stage.callee stage with
  | .add => BlsFp2AddStandard.ARM64.finish (BlsG2Double.ARM64.addBase (doubleBase base)) s
  | .sub => BlsFp2SubStandard.ARM64.finish (BlsG2Double.ARM64.subBase (doubleBase base)) s
  | .mul => runDecoded Mul.code s
  | .square => BlsFp2SquareStandard.ARM64.complete s

structure ChildResult (base : Word) (l : Layout) (stage : Stage) (start finish : Arm64.State)
    (events : List InstructionObservation) : Prop where
  path : LinkedExecution base start events finish
  effect : StageEffect l stage start.mem finish.mem
  replay : ChildTrace base start finish (Stage.callee stage) events
  pointers : Pointers l finish
  returned : finish.pc = start.readReg64 .lr
  live : finish.status = .Running
  frame : RegisterFrame protectedRegister start finish

theorem run_child {base : Word} (c : Invocation base) {s : Arm64.State} (stage : Stage)
    (placed : ImagesLoaded base s) (ctx : Context base c.cpu s)
    (go : AtChild base (layout c.cpu) stage s)
    (fresh : stage.fresh)
    (left : reduced (operandValue (layout c.cpu) s.mem stage.left))
    (right : reduced (operandValue (layout c.cpu) s.mem stage.right)) :
    ∃ events, ChildResult base (layout c.cpu) stage s (childOutput base stage s) events := by
  rcases stage with ⟨op, i, a, b⟩
  cases op
  · obtain ⟨routes, path, effect, ret, live, sp, regs⟩ := add.execution c i a b placed ctx go fresh left right
    exact ⟨_, path, effect, .add _ rfl routes, kept_pointers go.pointers regs sp, ret, live, keep_wrapper regs⟩
  · obtain ⟨routes, path, effect, ret, live, sp, regs⟩ := sub.execution c i a b placed ctx go fresh left right
    exact ⟨_, path, effect, .sub _ rfl routes, kept_pointers go.pointers regs sp, ret, live, keep_wrapper regs⟩
  · by_cases repeated : a = b
    · subst b
      obtain ⟨events, path, effect, ret, live, pointers, replay, facts⟩ := square_execution c i a placed ctx go fresh left
      let localCall := square_inputs c i a placed ctx go fresh left
      have result : ChildResult base (layout c.cpu) ⟨.mul, i, a, a⟩ s (BlsFp2SquareStandard.ARM64.complete s) events := by
        refine ⟨path, effect, ?_, pointers, ret, live, square_preserved facts⟩
        have route : ChildTrace base s (BlsFp2SquareStandard.ARM64.complete s) .square events :=
          .square localCall rfl replay
        simpa only [Stage.callee, if_pos rfl] using route
      exact ⟨events, by simpa only [childOutput, Stage.callee, if_pos rfl] using result⟩
    · obtain ⟨events, path, effect, ret, live, abi, replay⟩ := multiply_execution c i a b repeated fresh placed ctx go left right
      have regs := Crypto.BlsFp6Mul.ARM64.ModeledCPUABI.register_frame abi
      have result : ChildResult base (layout c.cpu) ⟨.mul, i, a, b⟩ s
          (runDecoded Mul.code s) events := by
        refine ⟨path, effect, ?_, kept_pointers go.pointers regs abi.stack, ret, live, keep_wrapper regs⟩
        simp only [Stage.callee, if_neg repeated]
        exact .mul replay
      exact ⟨events, by simpa only [childOutput, Stage.callee, if_neg repeated] using result⟩

end Crypto.BlsG2Add.ARM64
