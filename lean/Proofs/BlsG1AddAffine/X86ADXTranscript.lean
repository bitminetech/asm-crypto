import Proofs.BlsG1AddAffine.X86ADXDoubleCall
import Proofs.BlsG1AddAffine.X86ADXEmitPaths

set_option autoImplicit false

namespace Crypto.BlsG1AddAffine.X86_64.ADX

open X86
open Crypto.X86_64 (Event byteView)
open Crypto.ChaCha20.X86_64 (execute)

def infinityCheck (i : Cpu) : Bool := inputValue (layout i) (byteView i.mem) false (2 : Fin 3) == 0

def projectionCheck (i : Cpu) (y : Bool) : Bool :=
  if y then inputValue (layout i) (byteView i.mem) false (1 : Fin 3) == (projectionValues (layout i) (byteView i.mem)).2
  else inputValue (layout i) (byteView i.mem) false (0 : Fin 3) == (projectionValues (layout i) (byteView i.mem)).1

structure DoubleTrace {base : Val} (c : Invocation base) (s : Cpu) (events : List Event) : Prop where
  fragments :
    ∃ (args middle : List Event) (entry returned : Cpu) (nested : BlsG1Double.Standard.X86_64.ADX.Invocation (Image.double.address base)),
      args = wrapperEvents doubleArgs s ++
        [((execute doubleArgs s).rip,doubleCall,[⟨true,(execute doubleArgs s).regs.get .rsp-8#64,8⟩])] ∧
      DoubleArrival c entry ∧ DoubleDone c entry returned ∧ nested.cpu = entry ∧
      BlsG1Double.Standard.X86_64.ADX.Transcript nested returned middle ∧
      events = (args ++ middle) ++ wrapperEvents [jump 0x28a 0x67f] returned

inductive AfterX {base : Val} (c : Invocation base) : Cpu → List Event → Prop where
  | generic {s mid : Cpu} {arithmetic : List Event}
      (test : projectionCheck c.cpu false = false)
      (work : StagesWalk c genericSites s arithmetic mid)
      (ready : AtWrapper c mid 0x578)
      (emits : ResultCopyDone c mid (resultCopied mid)) :
      AfterX c s (arithmetic ++ wrapperEvents resultCopy mid)
  | doubles {s : Cpu} {finish : List Event}
      (x : projectionCheck c.cpu false = true) (y : projectionCheck c.cpu true = true)
      (entry : AtWrapper c s 0x209) (ready : AtWrapper c (execute Test.y.body s) 0x27f)
      (emits : DoubleTrace c (execute Test.y.body s) finish) :
      AfterX c s (wrapperEvents Test.y.body s ++ finish)
  | inverse {s : Cpu} {finish : List Event}
      (x : projectionCheck c.cpu false = true) (y : projectionCheck c.cpu true = false)
      (entry : AtWrapper c s 0x209) (ready : AtWrapper c (execute Test.y.body s) 0x28f)
      (emits : InverseTrace c (execute Test.y.body s) finish) :
      AfterX c s (wrapperEvents Test.y.body s ++ finish)

inductive BodyTail {base : Val} (c : Invocation base) : Cpu → List Event → Prop where
  | affine {s : Cpu} {events : List Event}
      (test : infinityCheck c.cpu = true) (ready : AtWrapper c s 0x53)
      (emits : AffineTrace c s events) : BodyTail c s events
  | finite {s projected : Cpu} {work tail : List Event}
      (test : infinityCheck c.cpu = false)
      (projection : StagesWalk c projectionSites s work projected)
      (entry : AtWrapper c projected 0x18f)
      (finish : AfterX c (execute Test.x.body projected) tail) :
      BodyTail c s (work ++ wrapperEvents Test.x.body projected ++ tail)

structure BodyTrace {base : Val} (c : Invocation base) (events : List Event) : Prop where
  fragments :
    ∃ tail, AtWrapper c (captured c.cpu) 0x1a ∧
      BodyTail c (execute Test.infinity.body (captured c.cpu)) tail ∧
      events = (wrapperEvents capture c.cpu ++ wrapperEvents Test.infinity.body (captured c.cpu)) ++ tail

structure Transcript {base : Val} (c : Invocation base) (events : List Event) : Prop where
  fragments :
    ∃ before body, BodyTrace c body ∧ CanReturn c before ∧ events = body ++ wrapperEvents release before

end Crypto.BlsG1AddAffine.X86_64.ADX
