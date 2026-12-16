import Proofs.KzgFft.ARMRaw
import Proofs.KzgFft.ARMHalf
import Proofs.KzgBatchInverse.ARMRuntime
set_option autoImplicit false
namespace Crypto.Kzg.Fft.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.FrSub (modulus modulusWords)
open Crypto.Kzg.FrMul (negInverse)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
def layoutAt (s : State) : Stack := ⟨s.sp,160,0,96⟩
def request (s : State) (k : Nat) (inverse : Bool) : Request := ⟨s.readReg64 .x0,s.readReg64 .x1,s.readReg64 .x2,s.readReg64 .x3,k,inverse⟩

def receiver (base : Address) (op : Field) := base + BitVec.ofInt 64 (delta op)

def link (base : Address) (op : Field) := base + BitVec.ofNat 64 (site op + 4)

structure Context where
  entry : State

  k : Nat
  inverse : Bool

namespace Context

abbrev base (c : Context) := c.entry.pc
abbrev frame (c : Context) := layoutAt c.entry
abbrev req (c : Context) := request c.entry c.k c.inverse
abbrev mul (c : Context) := receiver c.base .scale
abbrev add (c : Context) := receiver c.base .add
abbrev sub (c : Context) := receiver c.base .sub
abbrev Path (c : Context) := LinkedExecution (imageAt c.base)

end Context

structure Fixed (c : Context) (a : Region) : Prop where
  valid : a.Valid
  away : c.frame.area.Disjoint a
  frozen : Frozen c.req a

def addRegion (c : Context) : Region := ⟨c.add,96⟩
def subRegion (c : Context) : Region := ⟨c.sub,96⟩

def poolAt (c : Context) := c.mul + BitVec.ofNat 64 FrMul.arm64ModulusOffset
def pool (c : Context) : Region := ⟨poolAt c,40⟩
def mulRegion (c : Context) := FrMul.ARM64.programRegion c.mul

structure Ready (c : Context) (s : State) : Prop where
  layout : Layout c.req c.frame
  product : Fixed c (mulRegion c)
  constants : Fixed c (pool c)
  poolAligned : (poolAt c).toNat % 8 = 0
  mulCode : (FrMul.ARM64.program c.mul).CodeLoaded s.mem
  poolRead : ∀ p, (pool c).Contains p → s.mem.canRead p 1 = true
  modulusMatches : readLimbs s.mem (poolAt c) = modulusWords
  inverseMatches : s.mem.read64 (poolAt c + 32#64) = BitVec.ofNat 64 negInverse
  aligned : c.base.toNat % 4 = 0
  code : (wrapper c.base).CodeLoaded s.mem
  read : ∀ p, available c.req c.frame p → s.mem.canRead p 1 = true
  write : ∀ p, c.frame.area.Contains p ∨ c.req.writable p → s.mem.canWrite p 1 = true
  addition : Fixed c (addRegion c)
  subtraction : Fixed c (subRegion c)
  addCode : (FrAdd.ARM64.program c.add).CodeLoaded s.mem
  subCode : (FrSub.ARM64.program c.sub).CodeLoaded s.mem

variable {c : Context} {s : State}

theorem Ready.link_aligned (h : Ready c s) (k : Field) : (link c.base k).toNat % 4 = 0 := by
  have := h.aligned
  cases k <;> simp only [link,site,BitVec.toNat_add,BitVec.toNat_ofNat] <;> omega

end Crypto.Kzg.Fft.ARM64
