import Proofs.BlsPsi2.X86Return

namespace Crypto.BlsPsi2.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)

abbrev AffineResult := @Crypto.BlsG2Affine.X86_64.SerialResult

def scaledCPU (base : Val) (s : Cpu) :=
  Crypto.BlsFp2MulFp.X86_64.complete (scaleCPU base s)
def negInput (base : Val) (s : Cpu) := negateCPU base (selectedCPU false s)
def negOutput (base : Val) (s : Cpu) := Crypto.BlsFp2Neg.X86_64.fullRun (negInput base s)
def normalInput (base : Val) (s : Cpu) := selectedCPU true (negOutput base s)

structure Outer {base : Val} (c : Invocation base) (a : Cpu) (r : AffineResult (affineCall c) a)
    (events : List Event) (route : Crypto.BlsFp2Neg.X86_64.Trace) : Prop where
  scalePrep : LinkedReplay (wrapper base) c.authority a (scaleTrace a) (scaleCPU base a)
  scaleEntry : ScaleEntry c a (scaleCPU base a)
  scale : Crypto.BlsFp2MulFp.X86_64.Path (scaleCall r).cpu (scaleCall r).authority
      (scaleCPU base a) events (scaledCPU base a)
  scaled : Crypto.BlsFp2MulFp.X86_64.NativeResult (scaleCall r) (scaledCPU base a)
  scaleTrace : Crypto.BlsFp2MulFp.X86_64.CallObservation (scaleCPU base a) (scaleCall r).authority events
  chooseX : BeforeSelect c false (scaledCPU base a)
  selectX : LinkedReplay (wrapper base) c.authority (scaledCPU base a) (selectedTrace false (scaledCPU base a))
    (selectedCPU false (scaledCPU base a))
  negPrep : LinkedReplay (wrapper base) c.authority (selectedCPU false (scaledCPU base a))
    (negateTrace (selectedCPU false (scaledCPU base a))) (negInput base (scaledCPU base a))
  negEntry : NegEntry c (selectedCPU false (scaledCPU base a)) (negInput base (scaledCPU base a))
  neg : NegResult c (negInput base (scaledCPU base a)) (negOutput base (scaledCPU base a)) route
  chooseY : BeforeSelect c true (negOutput base (scaledCPU base a))
  selectY : LinkedReplay (wrapper base) c.authority (negOutput base (scaledCPU base a))
    (selectedTrace true (negOutput base (scaledCPU base a))) (normalInput base (scaledCPU base a))
  ready : BeforeNormal c (normalInput base (scaledCPU base a))
  normal : NormalEnd c (normalInput base (scaledCPU base a))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
theorem outer {base : Val} {c : Invocation base} {a : Cpu} (r : AffineResult (affineCall c) a) :
    ∃ events route, Outer c a r events route := by
  obtain ⟨prep,entry⟩ := scale_setup r
  obtain ⟨events,scale,result,observed⟩ := scale_run r
  have chooseX := x_select_ready r scale result
  have selectX := (select_stage chooseX).1
  obtain ⟨negPrep,negEntry⟩ := neg_setup chooseX
  obtain ⟨route,negative⟩ := neg_run negEntry (neg_values r scale result)
  have chooseY := y_select_ready negEntry negative
  have selectY := (select_stage chooseY).1
  have ready := normal_ready chooseY
  exact ⟨events,route,⟨prep,entry,scale,result,observed,chooseX,selectX,negPrep,negEntry,negative,chooseY,selectY,
    ready,normal_tail ready⟩⟩

end Crypto.BlsPsi2.X86_64
