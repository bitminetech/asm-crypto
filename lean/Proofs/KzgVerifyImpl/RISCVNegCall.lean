import Proofs.KzgVerifyImpl.RISCVJoin
import Proofs.KzgVerifyImpl.RISCVNeg
import Proofs.KzgVerifyImpl.ScalarSlots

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

open Crypto.KzgFrNeg
open Crypto.KzgFrNeg.RISCV64
open Crypto.Poly1305.RISCV64 (loaded)

def negSite (late : Bool) : CallSite := if late then .negZ else .negY
def negBase (base : Addr) := base + BitVec.ofInt 64 CallSite.negY.delta

variable {late : Bool}

theorem Launched.negArgs (h : Launched l arg base a s (negSite late)) :
    inputAddr s = l.scalarInput late ∧ resultAddr s = l.work := by
  have r := h.regs.actual
  cases late <;> exact r

structure NegSite (base : Addr) (cpu : CPU) : Prop where
  code : loaded Crypto.KzgFrNeg.riscvInstructions base cpu
  baseAligned : base.toNat % 8 = 0
  stackAligned : (cpu.reg 2#5).toNat % 16 = 0
  returnAligned : (cpu.reg 1#5).toNat % 2 = 0
  codeExtent : (codeRegion base).Valid
  constantExtent : (constantRegion base).Valid
  constantMatch : memoryWords cpu (base + BitVec.ofNat 64 riscvModulusOffset) = modulusWords
  separateCode : (fieldRegion (resultAddr cpu)).Disjoint (codeRegion base)
  separateConstant : (fieldRegion (resultAddr cpu)).Disjoint (constantRegion base)
  executable : cpu.mem.canExec base 172 = true
  writable : ∀ p, (fieldRegion (resultAddr cpu)).Contains p → cpu.mem.canWrite p 1 = true
  constantReadable : ∀ p, (constantRegion base).Contains p → cpu.mem.canRead p 1 = true
  inputReadable : ∀ p, (fieldRegion (inputAddr cpu)).Contains p → cpu.mem.canRead p 1 = true

def negCall (p : Entry l arg base a) (h : Launched l arg base a s (negSite late))
    (g : NegSite (negBase base) s) : Invocation (negBase base) := by
  have src := h.negArgs.1
  have dst := h.negArgs.2
  have v := p.space.layout
  have value := (h.data.operands.scalarInput late).range
  exact {
    cpu := s
    pc := by cases late <;> exact h.regs.pc
    code := g.code
    baseAligned := g.baseAligned
    stackAligned := g.stackAligned
    resultAligned := by rw [dst];exact v.aligned .work
    inputAligned := by rw [src];exact v.aligned (sourceSlot late)
    returnAligned := g.returnAligned
    codeExtent := g.codeExtent
    constantExtent := g.constantExtent
    constantMatch := g.constantMatch
    valid := by rw [src];exact value
    resultExtent := by rw [dst];exact v.negSpace.1
    inputExtent := by rw [src];exact (v.scalarInput late).1
    separateCode := g.separateCode
    separateConstant := g.separateConstant
    executable := g.executable
    writable := g.writable
    constantReadable := g.constantReadable
    inputReadable := g.inputReadable
    separateInput := by rw [dst,src];exact v.negSeparate late }

#print axioms negCall

#print axioms Launched.negArgs

end Crypto.Kzg.VerifyImpl.RISCV64.Stages
