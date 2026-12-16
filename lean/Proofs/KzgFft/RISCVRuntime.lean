import Proofs.KzgFft.RISCVRaw
import Proofs.KzgFft.RISCVHalf
import Proofs.KzgBatchInverse.RISCVRuntime
set_option autoImplicit false
namespace Crypto.Kzg.Fft.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.Kzg.Fft.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.FrSub (modulus modulusWords)
open Crypto.Kzg.FrMul (negInverse)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
def layoutAt (s : CPU) : Stack := ⟨s.reg 2#5,176,80,112⟩
def request (s : CPU) (k : Nat) (inverse : Bool) : Request := ⟨s.reg 10#5,s.reg 11#5,s.reg 12#5,s.reg 13#5,k,inverse⟩

def link (base : Address) (op : Field) := base + BitVec.ofNat 64 (site op + 4)

structure Context where
  entry : CPU

  k : Nat
  inverse : Bool

namespace Context

abbrev base (c : Context) := c.entry.pc
abbrev frame (c : Context) := layoutAt c.entry
abbrev req (c : Context) := request c.entry c.k c.inverse
abbrev mul (c : Context) := receiver c.base .scale
abbrev add (c : Context) := receiver c.base .add
abbrev sub (c : Context) := receiver c.base .sub
abbrev Path (c : Context) := Replay (images c.base)

end Context

structure Fixed (c : Context) (a : Region) : Prop where
  valid : a.Valid
  away : c.frame.area.Disjoint a
  frozen : Frozen c.req a

def addRegion (c : Context) : Region := ⟨c.add,byteLength FrAdd.riscvInstructions + 2⟩
def subRegion (c : Context) : Region := ⟨c.sub,byteLength FrSub.riscvInstructions + 2⟩

def poolAt (c : Context) := c.mul + BitVec.ofNat 64 FrMul.riscvModulusOffset
def pool (c : Context) : Region := ⟨poolAt c,40⟩
def mulRegion (c : Context) := FrMul.RISCV64.codeRegion c.mul

structure Ready (c : Context) (s : CPU) : Prop where
  layout : Layout c.req c.frame
  product : Fixed c (mulRegion c)
  constants : Fixed c (pool c)
  poolAligned : (poolAt c).toNat % 8 = 0
  mulAlign : c.mul.toNat % 2 = 0
  mulExec : s.mem.canExec c.mul (mulRegion c).bytes = true
  poolRead : ∀ p, (pool c).Contains p → s.mem.canRead p 1 = true
  modulusMatches : readLimbs s.mem (poolAt c) = modulusWords
  inverseMatches : s.mem.read64 (poolAt c + 32#64) = BitVec.ofNat 64 negInverse
  code : Loaded (images c.base) s.mem
  exec : CodeGrants Image.riscvInstructions c.base s
  read : ∀ p, available c.req c.frame p → s.mem.canRead p 1 = true
  write : ∀ p, c.frame.area.Contains p ∨ c.req.writable p → s.mem.canWrite p 1 = true
  suffix : ∀ i : Fin 2, s.mem.read8 (c.mul + BitVec.ofNat 64 (byteLength riscvInstructions + i.val)) =
    riscvFetchSuffix[i.val]!.toBitVec
  addition : Fixed c (addRegion c)
  subtraction : Fixed c (subRegion c)
  addExec : s.mem.canExec c.add (addRegion c).bytes = true
  addSuffix : ∀ i : Fin 2, s.mem.read8 (c.add + BitVec.ofNat 64 (byteLength FrAdd.riscvInstructions + i.val)) =
    FrAdd.riscvFetchSuffix[i.val]!.toBitVec
  subExec : s.mem.canExec c.sub (subRegion c).bytes = true
  subSuffix : ∀ i : Fin 2, s.mem.read8 (c.sub + BitVec.ofNat 64 (byteLength FrSub.riscvInstructions + i.val)) =
    FrSub.riscvFetchSuffix[i.val]!.toBitVec

variable {c : Context} {s : CPU}

theorem Ready.link_aligned (h : Ready c s) (k : Field) : (link c.base k).toNat % 2 = 0 := by
  have := h.exec.align
  cases k <;> simp only [link,site,BitVec.toNat_add,BitVec.toNat_ofNat] <;> omega

end Crypto.Kzg.Fft.RISCV64
