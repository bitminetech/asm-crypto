import Proofs.BlsG1AddAffine.RISCVEmitPaths
import Proofs.BlsG1AddAffine.RISCVEmitGeneric
import Proofs.BlsG1AddAffine.RISCVDecisions

set_option autoImplicit false

namespace Crypto.BlsG1AddAffine.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.AES128CTR.RISCV64 (observations)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.BlsFp6Mul.RISCV64 (view)

def infinityCheck (i : CPU) : Bool := inputValue (layout i) i.mem false (2 : Fin 3) == 0

def projectionCheck (i : CPU) (y : Bool) : Bool :=
  if y then inputValue (layout i) i.mem false (1 : Fin 3) == (projectionValues (layout i) i.mem).2
  else inputValue (layout i) i.mem false (0 : Fin 3) == (projectionValues (layout i) i.mem).1

structure DoubleTrace {base : Addr} (c : Invocation base) (s : CPU) (events : List (List Access)) : Prop where
  fragments :
    ∃ (middle : List (List Access)) (returned restricted : CPU)
      (nested : BlsG1Double.Standard.RISCV64.Invocation (Image.double.addr c.cpu)),
      AtDouble c (execute doubleCode s) ∧ DoubleDone c (execute doubleCode s) returned ∧
      nested.cpu = view (nestedScope (execute doubleCode s)) (execute doubleCode s) ∧
      BlsG1Double.Standard.RISCV64.Transcript nested restricted middle ∧
      events = (observations (aesOps doubleCode) s ++ middle) ++ observations (aesOps [jumpExit 0x122]) returned

inductive AfterX {base : Addr} (c : Invocation base) : CPU → List (List Access) → Prop where
  | generic {s mid : CPU} {arithmetic : List (List Access)}
      (test : projectionCheck c.cpu false = false)
      (work : StagesWalk c.cpu genericSites s arithmetic mid)
      (ready : AtWrapper c.cpu mid 0x256)
      (emits : ResultCopyDone c mid (resultCopied mid)) :
      AfterX c s (arithmetic ++ resultCopyTrace mid)
  | doubles {s : CPU} {finish : List (List Access)}
      (x : projectionCheck c.cpu false = true) (y : projectionCheck c.cpu true = true)
      (entry : AtWrapper c.cpu s 0xf0) (ready : AtWrapper c.cpu (Test.y.after s) 0x11a)
      (emits : DoubleTrace c (Test.y.after s) finish) :
      AfterX c s (Test.y.trace s ++ finish)
  | inverse {s : CPU} {finish : List (List Access)}
      (x : projectionCheck c.cpu false = true) (y : projectionCheck c.cpu true = false)
      (entry : AtWrapper c.cpu s 0xf0) (ready : AtWrapper c.cpu (Test.y.after s) 0x124)
      (emits : InverseTrace c (Test.y.after s) finish) :
      AfterX c s (Test.y.trace s ++ finish)

inductive BodyTail {base : Addr} (c : Invocation base) : CPU → List (List Access) → Prop where
  | affine {s : CPU} {events : List (List Access)}
      (test : infinityCheck c.cpu = true) (ready : AtWrapper c.cpu s 0x5a)
      (emits : AffineTrace c s events) : BodyTail c s events
  | finite {s projected : CPU} {work tail : List (List Access)}
      (test : infinityCheck c.cpu = false)
      (projection : StagesWalk c.cpu projectionSites s work projected)
      (entry : AtWrapper c.cpu projected 0xc8)
      (finish : AfterX c (Test.x.after projected) tail) :
      BodyTail c s (work ++ Test.x.trace projected ++ tail)

structure BodyTrace {base : Addr} (c : Invocation base) (events : List (List Access)) : Prop where
  fragments :
    ∃ tail, AtWrapper c.cpu (captured c.cpu) 0x3e ∧
      BodyTail c (Test.infinity.after (captured c.cpu)) tail ∧
      events = (observations (aesOps capture) c.cpu ++ Test.infinity.trace (captured c.cpu)) ++ tail

structure Transcript {base : Addr} (c : Invocation base) (events : List (List Access)) : Prop where
  fragments :
    ∃ before body, BodyTrace c body ∧ before.pc = c.cpu.pc+0x270#64 ∧ before.reg 2#5 = (layout c.cpu).work ∧
      events = body ++ observations (aesOps release) before

end Crypto.BlsG1AddAffine.RISCV64
