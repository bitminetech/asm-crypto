import Proofs.KzgVerifyImpl.RISCVMulPResult
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDeltaPrep

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.GeneratorMul
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrToBytes.RISCV64 (Image)

open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready)

open Crypto.BlsG1Double (pointRegion readPoint decode)
open Crypto.Kzg.G1Fft (HasPoint)

def call : Dispatch.Call := (940,"crypto_bls_g1_mul",-30656)
def target (ctx : Context) := Dispatch.target ctx.profile call ctx.base
def link (ctx : Context) := Dispatch.link 4 call ctx.base

variable {ctx : Context} {v : Input} {r : Region} {a : Batch} {i n cap : Nat} {s t : CPU}


open Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.Kzg.VerifyImpl.RISCV64.Stages (MulPSite)

structure Site (ctx : Context) (r : Region) (s : CPU) : Prop where
  pc : s.pc = target ctx
  ret : s.reg 1#5 = link ctx
  src : s.reg 10#5 = (tmp r).base
  exp : s.reg 11#5 = (Differences.scalar r).base
  dst : s.reg 12#5 = (multiple r).base
  access : MulPSite s
  extent : (entryStack s).Valid
  away : (entryStack s).Disjoint r

def Site.child (h : Site ctx r s) (ready : Ready r cap n)
    (generator : HasPoint s.mem (tmp r) EthLib.Cryptography.Bls.G1.generator) :
    Crypto.BlsG1Mul.Standard.RISCV64.Call (target ctx) := by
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
  have input : pointRegion (s.reg 10#5) = pointRegion (tmp r).base := by rw [x]
  have scalar : (⟨s.reg 11#5,32⟩ : Region) = ⟨(Differences.scalar r).base,32⟩ := by rw [y]
  have output : pointRegion (s.reg 12#5) = pointRegion (multiple r).base := by rw [z]
  exact {
    cpu := s
    pc := h.pc
    canonicalInput := by rw [x];exact point.1
    curve := by unfold nativeInput;rw [x];exact point.2
    resources := {
      loaded := g.loaded
      grants := g.grants
      stack := ⟨h.extent,g.stackRead,g.stackWrite⟩
      stackAligned := g.stackAligned
      linkAligned := g.linkAligned
      inputs := {
        pointRead := ⟨by rw [input];exact gen.valid,g.pointRead⟩
        scalarRead := ⟨by rw [scalar];exact sc.valid,g.scalarRead⟩
        pointAligned := by rw [x];exact gen.aligned
        scalarAligned := by rw [y];exact sc.aligned
        pointAway := by rw [input];exact fun q hit => h.away q ⟨hit.1,gen.inside q hit.2⟩
        scalarAway := by rw [scalar];exact fun q hit => h.away q ⟨hit.1,sc.inside q hit.2⟩ }
      literal := g.literal
      child := g.child
      output := {
        valid := by rw [output];exact out.valid
        aligned := by rw [z];exact out.aligned
        writable := g.writable
        stackAway := by rw [output];exact fun q hit => h.away q ⟨hit.1,out.inside q hit.2⟩
        literalAway := g.literalAway
        poolAway := g.poolAway
        oneAway := g.oneAway
        codeAway := g.codeAway } } }

#print axioms Site.child

end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.GeneratorMul
