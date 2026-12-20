import Proofs.KzgVerifyImpl.ARMJoin
import Proofs.KzgVerifyImpl.PointSteps
import Proofs.BlsG1Mul.ARMStandardAmbient

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.KzgVerifyImpl.Image

variable {arg : Input} {b : State}

open Crypto.BlsG1Mul.ARM64.Standard
open Crypto.BlsG1Double (pointRegion readPoint decode)
open Crypto.HMACSHA256 (stackRegion)

def mulPBase (base : Address) := base + BitVec.ofInt 64 CallSite.mulP.delta

theorem mulPArgs (h : Launched l arg base a s .mulP) :
    s.readReg64 .x0 = l.p ∧ s.readReg64 .x1 = l.scalar ∧ s.readReg64 .x2 = l.work := h.regs.actual

theorem mulPStack (h : Launched l arg base a s .mulP) :
    outerStack s = stackRegion (stack a).child 1952 := by
  unfold outerStack
  rw [h.regs.sp]
  rfl

structure MulPSite (base : Address) (s : State) : Prop where
  loaded : (Crypto.BlsG1Mul.ARM64.Standard.program base).CodeLoaded s.mem
  aligned : s.spAligned = true
  code : EntryCode base s
  stackRead : ∀ a, (outerStack s).Contains a → s.mem.canRead a 1 = true
  stackWrite : ∀ a, (outerStack s).Contains a → s.mem.canWrite a 1 = true
  pointRead : ∀ a, (entryPoint s).Contains a → s.mem.canRead a 1 = true
  scalarRead : ∀ a, (entryScalar s).Contains a → s.mem.canRead a 1 = true
  outputWrite : ∀ a, (entryOutput s).Contains a → s.mem.canWrite a 1 = true
  outputPool : ∀ op, (entryOutput s).Disjoint (Crypto.BlsG1Add.Standard.ARM64.constantPool (addBase base) op)
  outputOne : (entryOutput s).Disjoint (Crypto.BlsG1Add.Standard.ARM64.onePool (addBase base))
  outputCode : ∀ image, (entryOutput s).Disjoint (Crypto.BlsG1Add.Standard.ARM64.imageRegion (addBase base) image)

def mulPCall (p : Entry l arg base a) (h : Launched l arg base a s .mulP) (g : MulPSite (mulPBase base) s) :
    AmbientCall (mulPBase base) := by
  have v := p.space.layout
  have point := AfterGenP.valid h.data
  have x := (mulPArgs h).1
  have y := (mulPArgs h).2.1
  have z := (mulPArgs h).2.2
  have fit : 1952 ≤ (stack a).depth := by change 1952 ≤ 3856;decide
  have input : entryPoint s = pointRegion l.p := by unfold entryPoint;rw [x]
  have scalar : entryScalar s = ⟨l.scalar,32⟩ := by unfold entryScalar;rw [y]
  have output : entryOutput s = pointRegion l.work := by unfold entryOutput;rw [z]
  exact {
    cpu := s
    pc := h.regs.pc
    live := h.regs.live
    loaded := g.loaded
    aligned := g.aligned
    code := g.code
    canonical := by rw [x];exact point.1
    curve := by unfold inputPoint;rw [x];exact point.2
    memory := {
      stackValid := by rw [mulPStack h];exact Stack.child_valid p.space.room fit
      stackRead := g.stackRead
      stackWrite := g.stackWrite
      pointValid := by rw [input];exact v.extent .p
      pointAway := by rw [mulPStack h,input];exact p.space.away fit .p 144 (by decide)
      pointRead := g.pointRead
      scalarValid := by rw [scalar];exact v.extent .scalar
      scalarAway := by rw [mulPStack h,scalar];exact p.space.away fit .scalar 32 (by decide)
      scalarRead := g.scalarRead
      outputValid := by rw [output];exact (v.headSlot .work 144 (by decide)).1
      outputAway := by rw [mulPStack h,output];exact p.space.away fit .work 144 (by decide)
      outputPointAway := by rw [output,input];exact v.splitHeads .work .p 144 144 (by decide) (by decide) (by decide)
      outputScalarAway := by rw [output,scalar];exact v.splitHeads .work .scalar 144 32 (by decide) (by decide) (by decide)
      outputWrite := g.outputWrite
      outputAligned := by rw [z];exact v.aligned .work
      outputPool := g.outputPool
      outputOne := g.outputOne
      outputCode := g.outputCode } }

#print axioms mulPCall

#print axioms mulPArgs
#print axioms mulPStack

end Crypto.Kzg.VerifyImpl.ARM64.Stages
