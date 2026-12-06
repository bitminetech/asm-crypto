import Proofs.BlsG1AddAffine.ARMReadOnly
import Proofs.BlsG1AddAffine.ARMUsePlan
import Proofs.BlsG1AddAffine.ARMEmitDouble
import Proofs.BlsG1AddAffine.ARMEmitInverse

set_option autoImplicit false

namespace Crypto.BlsG1AddAffine.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay)

def infinityCheck (i : State) : Bool := inputValue (layout i) i.mem false (2 : Fin 3) == 0

def projectionCheck (i : State) (y : Bool) : Bool :=
  if y then inputValue (layout i) i.mem false (1 : Fin 3) == (projectionValues (layout i) i.mem).2
  else inputValue (layout i) i.mem false (0 : Fin 3) == (projectionValues (layout i) i.mem).1

inductive AfterX (base : Word) (i : State) :
    State → State → List InstructionObservation → Prop where
  | generic {s mid out : State} {arithmetic copy : List InstructionObservation}
      (test : projectionCheck i false = false)
      (entry : AtWrapper base i s 548)
      (work : StagesReplay base i genericSites s arithmetic mid)
      (ready : AtWrapper base i mid 884)
      (emits : Replay (Image.wrapper.program base) mid (copyResult .sp 480 9) copy out) :
      AfterX base i s out (arithmetic ++ copy)
  | doubles {s mid out : State} {check finish : List InstructionObservation}
      (x : projectionCheck i false = true)
      (y : projectionCheck i true = true)
      (entry : AtWrapper base i s 348)
      (branch : Replay (Image.wrapper.program base) s (coordinateCode true) check mid)
      (ready : AtWrapper base i mid 440)
      (emits : DoubleTrace base i mid out finish) :
      AfterX base i s out (check ++ finish)
  | inverse {s mid out : State} {check finish : List InstructionObservation}
      (x : projectionCheck i false = true)
      (y : projectionCheck i true = false)
      (entry : AtWrapper base i s 348)
      (branch : Replay (Image.wrapper.program base) s (coordinateCode true) check mid)
      (ready : AtWrapper base i mid 456)
      (emits : Replay (Image.wrapper.program base) mid inverseCode finish out) :
      AfterX base i s out (check ++ finish)

inductive BodyTail (base : Word) (i : State) :
    State → State → List InstructionObservation → Prop where
  | affine {s out : State} {events : List InstructionObservation}
      (test : infinityCheck i = true)
      (ready : AtWrapper base i s 96)
      (emits : Replay (Image.wrapper.program base) s
        (copyResult .x21 0 6 ++ writeOne 152 96 ++ [.b 776]) events out) :
      BodyTail base i s out events
  | finite {s p afterX out : State} {work check tail : List InstructionObservation}
      (test : infinityCheck i = false)
      (start : AtWrapper base i s 192)
      (projection : StagesReplay base i projectionSites s work p)
      (entry : AtWrapper base i p 256)
      (branch : Replay (Image.wrapper.program base) p (coordinateCode false) check afterX)
      (finish : AfterX base i afterX out tail) :
      BodyTail base i s out (work ++ check ++ tail)

structure BodyTrace (base : Word) (i out : State) (events : List InstructionObservation) : Prop where
  fragments :
    ∃ cap first head scan tail,
      Replay (Image.wrapper.program base) i capture head cap ∧ AtWrapper base i cap 44 ∧
      Replay (Image.wrapper.program base) cap (scanZero ++ [.bCond .NE 100]) scan first ∧
      BodyTail base i first out tail ∧ events = (head ++ scan) ++ tail

structure Transcript {base : Word} (c : Invocation base) (out : State) (events : List InstructionObservation) : Prop where
  fragments :
    ∃ before body tail, BodyTrace base c.cpu before body ∧ CanReturn c before ∧
      Replay (Image.wrapper.program base) before release tail out ∧ events = body ++ tail

end Crypto.BlsG1AddAffine.ARM64
