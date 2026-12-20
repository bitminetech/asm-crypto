import Proofs.KzgVerifyImpl.RISCVNegResult
import Proofs.KzgVerifyImpl.Canonical
import Proofs.KzgFrCanonical.RISCVInvocation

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

open Crypto.Kzg.FrCanonical.RISCV64
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Kzg.FrSub (modulusWords)
open Crypto.Poly1305.RISCV64 (loaded)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256 (stackRegion)

def canonSite (late : Bool) : CallSite := if late then .canonZ else .canonY
def canonBase (base : Addr) := base + BitVec.ofInt 64 CallSite.canonY.delta

variable {late : Bool}

theorem canonOrigin (late : Bool) : origin (canonSite late) = negAfter late := by cases late <;> rfl

theorem Launched.canonArgs (h : Launched l arg base a s (canonSite late)) :
    s.reg 10#5 = l.work ∧ s.reg 11#5 = l.scalar := by
  have r := h.regs.actual
  cases late <;> exact r

theorem Launched.canonIO (h : Launched l arg base a s (canonSite late)) :
    inputRegion s = ⟨l.work,32⟩ ∧ outputRegion s = ⟨l.scalar,32⟩ := by
  rw [inputRegion,outputRegion,h.canonArgs.1,h.canonArgs.2]
  exact ⟨rfl,rfl⟩

theorem Launched.canonStack (h : Launched l arg base a s (canonSite late)) :
    Crypto.Kzg.FrCanonical.RISCV64.stackRegion s = Crypto.HMACSHA256.stackRegion (stack a).child 224 := by
  unfold Crypto.Kzg.FrCanonical.RISCV64.stackRegion
  rw [h.regs.sp]
  rfl

structure CanonSite (base : Addr) (cpu : CPU) : Prop where
  image : ∀ i : Crypto.Kzg.FrCanonical.RISCV64.Image, loaded i.bytes (i.address base) cpu
  fetchSuffix : ∀ (i : Crypto.Kzg.FrCanonical.RISCV64.Image) (j : Fin 2),
    cpu.mem.read8 (i.address base + BitVec.ofNat 64 (byteLength i.bytes + j.val)) =
      i.fetchSuffix[j.val]!.toBitVec
  imageValid : ∀ i : Crypto.Kzg.FrCanonical.RISCV64.Image, (imageRegion base i).Valid
  executable : ∀ i : Crypto.Kzg.FrCanonical.RISCV64.Image, cpu.mem.canExec (i.address base) (byteLength i.bytes + 2) = true
  codeAlign : base.toNat % 2 = 0
  multiplyAlign : (multiplyBase base).toNat % 2 = 0
  stackAlign : (cpu.reg 2#5).toNat % 16 = 0
  returnAlign : (cpu.reg 1#5).toNat % 2 = 0
  constantAlign : (constantRegion base).base.toNat % 8 = 0
  constantValid : (constantRegion base).Valid
  scopeSeparated : ∀ p, (scope base cpu).shared p → ¬(scope base cpu).exclusive p
  readInput : ∀ p, (inputRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  readConstants : ∀ p, (constantRegion base).Contains p → cpu.mem.canRead p 1 = true
  readStack : ∀ p, (Crypto.Kzg.FrCanonical.RISCV64.stackRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (Crypto.Kzg.FrCanonical.RISCV64.stackRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  writeOutput : ∀ p, (outputRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  constants : readLimbs cpu.mem (constantRegion base).base = modulusWords
  inverse : cpu.mem.read64 ((constantRegion base).base + 32#64) = BitVec.ofNat 64 Crypto.Kzg.FrMul.negInverse

def canonCall (p : Entry l arg base a) (h : Launched l arg base a s (canonSite late))
    (g : CanonSite (canonBase base) s) : Crypto.Kzg.FrCanonical.RISCV64.Invocation (canonBase base) := by
  have src := h.canonIO.1
  have dst := h.canonIO.2
  have v := p.space.layout
  have fit : 224 ≤ (stack a).depth := by change 224 ≤ 3952; decide
  have stackOK : (Crypto.Kzg.FrCanonical.RISCV64.stackRegion s).Valid ∧ Within (Crypto.Kzg.FrCanonical.RISCV64.stackRegion s) (stack a).full := by
    rw [h.canonStack]
    exact ⟨Stack.child_valid p.space.room fit,Stack.child_in p.space.room fit⟩
  exact {
    cpu := s
    pc := by cases late <;> exact h.regs.pc
    image := g.image
    fetchSuffix := g.fetchSuffix
    imageValid := g.imageValid
    executable := g.executable
    codeAlign := g.codeAlign
    multiplyAlign := g.multiplyAlign
    stackAlign := g.stackAlign
    returnAlign := g.returnAlign
    inputAlign := by rw [src];exact v.aligned .work
    outputAlign := by rw [dst];exact v.aligned .scalar
    constantAlign := g.constantAlign
    stackRoom := by rw [h.regs.sp];exact Nat.le_trans fit (Stack.available p.space.room)
    stackValid := stackOK.1
    inputValid := by rw [src];exact v.negSpace.1
    outputValid := by rw [dst];exact v.scalarSpace.1
    constantValid := g.constantValid
    outputInput := by rw [src,dst];exact v.canonSeparate
    stackInput := by rw [src];exact p.space.stackSlice stackOK.2 .work v.negSpace.2
    stackOutput := by rw [dst];exact p.space.stackSlice stackOK.2 .scalar v.scalarSpace.2
    scopeSeparated := g.scopeSeparated
    readInput := g.readInput
    readConstants := g.readConstants
    readStack := g.readStack
    writeStack := g.writeStack
    writeOutput := g.writeOutput
    constants := g.constants
    inverse := g.inverse }

#print axioms canonCall

#print axioms canonOrigin
#print axioms Launched.canonArgs
#print axioms Launched.canonIO
#print axioms Launched.canonStack

end Crypto.Kzg.VerifyImpl.RISCV64.Stages
