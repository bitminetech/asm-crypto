import Proofs.KzgVerifyImpl.ARMMulPResult
import Proofs.KzgVerifyBlobKzgProofBatch.ARMDeltaPrep

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.GeneratorMul
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Imported (BorrowEnvironment)


open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready)

open Crypto.BlsG1Double (pointRegion readPoint decode)
open Crypto.Kzg.G1Fft (HasPoint)

def call : Dispatch.Call := (996,"crypto_bls_g1_mul",-43632)
def target (ctx : Context) := Dispatch.target ctx.profile call ctx.base
def link (ctx : Context) := Dispatch.link 4 call ctx.base

variable {ctx : Context} {v : Input} {r : Region} {a : Batch} {i n cap : Nat} {s t : State}


open Crypto.BlsG1Mul.ARM64.Standard
open Crypto.Kzg.VerifyImpl.ARM64.Stages (MulPSite)

structure Site (ctx : Context) (r : Region) (s : State) : Prop where
  pc : s.pc = target ctx
  ret : s.readReg64 .lr = link ctx
  src : s.readReg64 .x0 = (tmp r).base
  exp : s.readReg64 .x1 = (Differences.scalar r).base
  dst : s.readReg64 .x2 = (multiple r).base
  access : MulPSite (target ctx) s
  extent : (outerStack s).Valid
  away : (outerStack s).Disjoint r
  live : s.status = .Running

def Site.child (h : Site ctx r s) (ready : Ready r cap n)
    (generator : HasPoint s.mem (tmp r) EthLib.Cryptography.Bls.G1.generator) :
    Crypto.BlsG1Mul.ARM64.Standard.AmbientCall (target ctx) := by
  have gen := ready.usable 524784 144 (by decide) (by have := ready.space;omega)
  have sc := ready.usable 524320 32 (by decide) (by have := ready.space;omega)
  have out := ready.usable 524928 144 (by decide) (by have := ready.space;omega)
  have point : BlsG1Neg.Valid (readPoint s.mem (tmp r).base) ∧
      BlsG1Double.onCurve (decode (readPoint s.mem (tmp r).base)) :=
    ⟨generator.canonical,by rw [generator.value];exact generator.curve⟩
  have x := h.src
  have y := h.exp
  have z := h.dst
  have g := h.access
  have input : entryPoint s = pointRegion (tmp r).base := by unfold entryPoint;rw [x]
  have scalar : entryScalar s = ⟨(Differences.scalar r).base,32⟩ := by unfold entryScalar;rw [y]
  have output : entryOutput s = pointRegion (multiple r).base := by unfold entryOutput;rw [z]
  exact {
    cpu := s
    pc := h.pc
    live := h.live
    loaded := g.loaded
    aligned := g.aligned
    code := g.code
    canonical := by rw [x];exact point.1
    curve := by unfold inputPoint;rw [x];exact point.2
    memory := {
      stackValid := h.extent
      stackRead := g.stackRead
      stackWrite := g.stackWrite
      pointValid := by rw [input];exact gen.valid
      pointAway := by rw [input];exact fun q hit => h.away q ⟨hit.1,gen.inside q hit.2⟩
      pointRead := g.pointRead
      scalarValid := by rw [scalar];exact sc.valid
      scalarAway := by rw [scalar];exact fun q hit => h.away q ⟨hit.1,sc.inside q hit.2⟩
      scalarRead := g.scalarRead
      outputValid := by rw [output];exact out.valid
      outputAway := by rw [output];exact fun q hit => h.away q ⟨hit.1,out.inside q hit.2⟩
      outputPointAway := by rw [output,input];exact fun q hit => ready.separate (a := 524784) (al := 144) (b := 524928) (bl := 144) (by decide) (by have := ready.space;omega) q hit.symm
      outputScalarAway := by rw [output,scalar];exact fun q hit => ready.separate (a := 524320) (al := 32) (b := 524928) (bl := 144) (by decide) (by have := ready.space;omega) q hit.symm
      outputWrite := g.outputWrite
      outputAligned := by rw [z];exact out.aligned
      outputPool := g.outputPool
      outputOne := g.outputOne
      outputCode := g.outputCode } }

#print axioms Site.child

end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.GeneratorMul
