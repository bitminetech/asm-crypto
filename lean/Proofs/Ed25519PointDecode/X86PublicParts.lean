import Proofs.Ed25519PointDecode.X86ControlTrace
import Proofs.Ed25519PointDecode.X86ExecuteStage

namespace Crypto.Ed25519.PointDecode.X86_64

open X86
open Crypto.X86_64 (Event)
open Crypto.SHA512Block.X86_64 (blockObservation)

inductive Part where
  | control (fragment : ControlFragment)
  | field (i : Fin fieldStages.size) (corrected : Bool)

inductive PublicPart {base : Val} (c : Caller base) : Part → List Event → Prop where
  | control {f : ControlFragment} {s : Cpu}
      (place : Placement base c s) (pc : s.rip = base + BitVec.ofNat 64 f.offset)
      (live : (run f.code s).ms = none) : PublicPart c (.control f) (blockObservation f.code s)
  | field {i : Fin fieldStages.size} {k : Bool} {s out : Cpu} {events : List Event}
      (pc : s.rip = base + BitVec.ofNat 64 (stageAt i).startPC)
      (exponent : (stageAt i).operation = .pow →
        slotValue c s (.literal exponentOffset) = Crypto.Ed25519.PointDecode.RISCV64.fieldOperations.exponent)
      (stage : StageExecution c s out i k events) : PublicPart c (.field i k) events

theorem PublicPart.controlObserved {base : Val} {c : Caller base} {s : Cpu} {events : List Event}
    (f : ControlFragment) (place : Placement base c s)
    (pc : s.rip = base + BitVec.ofNat 64 f.offset) (live : (run f.code s).ms = none)
    (witness : events = blockObservation f.code s) : PublicPart c (.control f) events :=
  witness.symm ▸ .control place pc live

theorem PublicPart.fixedField {base : Val} {c : Caller base} {s out : Cpu}
    (i : Fin fieldStages.size) {k : Bool} {events : List Event} (nonpower : (stageAt i).operation ≠ .pow)
    (pc : s.rip = base + BitVec.ofNat 64 (stageAt i).startPC)
    (run : StageExecution c s out i k events) : PublicPart c (.field i k) events :=
  .field pc (fun hit => False.elim (nonpower hit)) run

theorem PublicPart.paired {base : Val} {c d : Caller base} {part : Part} {a b : List Event}
    (one : PublicPart c part a) (other : PublicPart d part b)
    (sp : c.cpu.regs.get .rsp = d.cpu.regs.get .rsp)
    (out : c.cpu.regs.get .rsi = d.cpu.regs.get .rsi) : a = b := by
  cases one with
  | control lc pc live =>
    cases other with
    | control rc pc' live' =>
      exact ControlFragment.observedPublic _ lc.live rc.live live live' (pc.trans pc'.symm)
        (lc.stack.trans ((congrArg (· - 408#64) sp).trans rc.stack.symm))
        (lc.output.trans (out.trans rc.output.symm))
  | field pc exp stage =>
    cases other with
    | field pc' exp' stage' =>
      exact stage.paired stage' pc pc' sp out (fun pow => (exp pow).trans (exp' pow).symm)

inductive PublicTrace {base : Val} (c : Caller base) : List Part → List Event → Prop where
  | nil : PublicTrace c [] []
  | cons {label : Part} {labels : List Part} {front tail : List Event}
      (one : PublicPart c label front) (rest : PublicTrace c labels tail) :
      PublicTrace c (label :: labels) (front ++ tail)

theorem PublicTrace.single {base : Val} {c : Caller base} {part : Part} {events : List Event}
    (one : PublicPart c part events) : PublicTrace c [part] events := by
  simpa only [List.append_nil] using PublicTrace.cons one .nil

theorem PublicTrace.append {base : Val} {c : Caller base} {xs ys : List Part} {a b : List Event}
    (one : PublicTrace c xs a) (other : PublicTrace c ys b) : PublicTrace c (xs ++ ys) (a ++ b) := by
  induction one with
  | nil => exact other
  | cons front _ ih => simpa only [List.cons_append, List.append_assoc] using PublicTrace.cons front ih

theorem PublicTrace.paired {base : Val} {c d : Caller base} {parts : List Part} {a b : List Event}
    (one : PublicTrace c parts a) (other : PublicTrace d parts b)
    (sp : c.cpu.regs.get .rsp = d.cpu.regs.get .rsp)
    (out : c.cpu.regs.get .rsi = d.cpu.regs.get .rsi) : a = b := by
  induction one generalizing b with
  | nil => cases other; rfl
  | cons first _ ih =>
    cases other with
    | cons second rest => rw [first.paired second sp out, ih rest]

end Crypto.Ed25519.PointDecode.X86_64
