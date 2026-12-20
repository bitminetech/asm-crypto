import Proofs.KzgVerifyImpl.RISCVJoin
import Proofs.KzgVerifyImpl.PointSteps
import Proofs.BlsG1Mul.RISCVStandardAmbient

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.KzgVerifyImpl.Image

variable {arg : Input} {b : CPU}

open Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.BlsG1Double (pointRegion readPoint decode)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsG1Add.Standard.RISCV64 (WriteWindow poolRegion oneRegion extent)

def mulPBase (base : Addr) := base + BitVec.ofInt 64 CallSite.mulP.delta

theorem mulPArgs (h : Launched l arg base a s .mulP) :
    s.reg 10#5 = l.p ∧ s.reg 11#5 = l.scalar ∧ s.reg 12#5 = l.work := h.regs.actual

theorem mulPStack (h : Launched l arg base a s .mulP) :
    entryStack s = stackRegion (stack a).child 2048 := by
  unfold entryStack
  rw [h.regs.sp]
  rfl

structure MulPSite (s : CPU) : Prop where
  loaded : Crypto.RISCV64.Linked.Loaded (imagesAt s) s.mem
  grants : ImageGrants s s
  stackAligned : (s.reg 2#5).toNat % 16 = 0
  linkAligned : (s.reg 1#5).toNat % 2 = 0
  stackRead : ∀ p, (entryStack s).Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (entryStack s).Contains p → s.mem.canWrite p 1 = true
  pointRead : ∀ p, (pointRegion (s.reg 10#5)).Contains p → s.mem.canRead p 1 = true
  scalarRead : ∀ p, (⟨s.reg 11#5,32⟩ : Region).Contains p → s.mem.canRead p 1 = true
  literal : EntryLiteral s
  child : EntryChildCode s
  writable : WriteWindow (pointRegion (s.reg 12#5)) s.mem
  literalAway : (pointRegion (s.reg 12#5)).Disjoint (entryLiteral s)
  poolAway : ∀ op, (pointRegion (s.reg 12#5)).Disjoint (poolRegion ({s with pc := addBase s.pc} : CPU) op)
  oneAway : (pointRegion (s.reg 12#5)).Disjoint (oneRegion ({s with pc := addBase s.pc} : CPU))
  codeAway : ∀ r, (pointRegion (s.reg 12#5)).Disjoint (extent ({s with pc := addBase s.pc} : CPU) r)

def mulPCall (p : Entry l arg base a) (h : Launched l arg base a s .mulP) (g : MulPSite s) :
    Crypto.BlsG1Mul.Standard.RISCV64.Call (mulPBase base) := by
  have v := p.space.layout
  have point := AfterGenP.valid h.data
  have x := (mulPArgs h).1
  have y := (mulPArgs h).2.1
  have z := (mulPArgs h).2.2
  have fit : 2048 ≤ (stack a).depth := by change 2048 ≤ 3952;decide
  have input : pointRegion (s.reg 10#5) = pointRegion l.p := by rw [x]
  have scalar : (⟨s.reg 11#5,32⟩ : Region) = ⟨l.scalar,32⟩ := by rw [y]
  have output : pointRegion (s.reg 12#5) = pointRegion l.work := by rw [z]
  exact {
    cpu := s
    pc := h.regs.pc
    canonicalInput := by rw [x];exact point.1
    curve := by unfold nativeInput;rw [x];exact point.2
    resources := {
      loaded := g.loaded
      grants := g.grants
      stack := ⟨by rw [mulPStack h];exact Stack.child_valid p.space.room fit,g.stackRead,g.stackWrite⟩
      stackAligned := g.stackAligned
      linkAligned := g.linkAligned
      inputs := {
        pointRead := ⟨by rw [input];exact v.extent .p,g.pointRead⟩
        scalarRead := ⟨by rw [scalar];exact v.extent .scalar,g.scalarRead⟩
        pointAligned := by rw [x];exact v.aligned .p
        scalarAligned := by rw [y];exact v.aligned .scalar
        pointAway := by rw [mulPStack h,input];exact p.space.away fit .p 144 (by decide)
        scalarAway := by rw [mulPStack h,scalar];exact p.space.away fit .scalar 32 (by decide) }
      literal := g.literal
      child := g.child
      output := {
        valid := by rw [output];exact (v.headSlot .work 144 (by decide)).1
        aligned := by rw [z];exact v.aligned .work
        writable := g.writable
        stackAway := by rw [mulPStack h,output];exact p.space.away fit .work 144 (by decide)
        literalAway := g.literalAway
        poolAway := g.poolAway
        oneAway := g.oneAway
        codeAway := g.codeAway } } }

#print axioms mulPCall

#print axioms mulPArgs
#print axioms mulPStack

end Crypto.Kzg.VerifyImpl.RISCV64.Stages
