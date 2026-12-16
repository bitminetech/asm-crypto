import Proofs.KzgFft.X86Raw
import Proofs.KzgFft.X86Half
import Proofs.KzgBatchInverse.X86Runtime
set_option autoImplicit false
namespace Crypto.Kzg.Fft.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.FrSub (modulus modulusWords)
open Crypto.Kzg.FrMul (negInverse)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
def layoutAt (s : Cpu) : Stack := ⟨s.regs.get .rsp,136,72,48⟩
def request (s : Cpu) (k : Nat) (inverse : Bool) : Request := ⟨s.regs.get .rdi,s.regs.get .rsi,s.regs.get .rdx,s.regs.get .rcx,k,inverse⟩

def link (base : Address) (op : Field) := base + BitVec.ofNat 64 (site op + 5)

structure Context where
  entry : Cpu
  adx : Bool
  auth : Authority

  k : Nat
  inverse : Bool

namespace Context

abbrev base (c : Context) := c.entry.rip
abbrev frame (c : Context) := layoutAt c.entry
abbrev req (c : Context) := request c.entry c.k c.inverse
abbrev mul (c : Context) := receiver c.adx c.base .scale
abbrev add (c : Context) := receiver c.adx c.base .add
abbrev sub (c : Context) := receiver c.adx c.base .sub
abbrev Path (c : Context) := Walk c.adx c.base c.auth

end Context

structure Fixed (c : Context) (a : Region) : Prop where
  valid : a.Valid
  away : c.frame.area.Disjoint a
  frozen : Frozen c.req a

def addRegion (c : Context) : Region := ⟨c.add,104⟩
def subRegion (c : Context) : Region := ⟨c.sub,100⟩

def poolAt (c : Context) := c.mul + BitVec.ofNat 64 FrMul.x86ModulusOffset
def pool (c : Context) : Region := ⟨poolAt c,40⟩
def mulRegion (c : Context) := FrMul.X86_64.codeRegion c.mul

structure Ready (c : Context) (s : Cpu) : Prop where
  layout : Layout c.req c.frame
  product : Fixed c (mulRegion c)
  constants : Fixed c (pool c)
  poolAligned : (poolAt c).toNat % 8 = 0
  mulCode : FrMul.X86_64.loaded c.mul s
  mulExec : ∀ p, (mulRegion c).Contains p → canonical p = true ∧ c.auth.executable p
  poolRead : ∀ p, (pool c).Contains p → canonical p = true ∧ c.auth.readable p
  modulusMatches : FrMul.pack (FrMul.X86_64.correctionConstants s c.mul) = modulus
  inverseMatches : FrMul.X86_64.constantWord s c.mul 32 = BitVec.ofNat 64 negInverse
  code : loaded (instructions c.adx) c.base s
  rights : CodeAuthority (instructions c.adx) c.base c.auth
  read : ∀ p, available c.req c.frame p → canonical p = true ∧ c.auth.readable p
  write : ∀ p, c.frame.area.Contains p ∨ c.req.writable p → canonical p = true ∧ c.auth.writable p
  addition : Fixed c (addRegion c)
  subtraction : Fixed c (subRegion c)
  addCode : loaded FrAdd.x86Instructions c.add s
  subCode : loaded FrSub.x86Instructions c.sub s
  addRights : CodeAuthority FrAdd.x86Instructions c.add c.auth
  subRights : CodeAuthority FrSub.x86Instructions c.sub c.auth

variable {c : Context} {s : Cpu}

end Crypto.Kzg.Fft.X86_64
