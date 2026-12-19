import Proofs.BlsKeyValidatePoint.X86Equal
import Proofs.BlsCoreVerify.X86KeyDecision
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerify.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerify.X86_64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsCoreVerify.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : Cpu} {fast : Bool} {auth right : Authority}

open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsG1Uncompress.X86_64 (callerEncoded)

def keyBase (base : Val) := base + BitVec.ofInt 64 x86ValidateDelta

theorem Arrived.key_bytes (p : Entry l msg dst base fast auth a) (h : Arrived l msg fast base a s .validate) :
    callerEncoded s = publicKey l (memory a) := by
  refine Eq.trans ?_ (key_preserved p.inputs.space (p.effect.trans h.trail.toEffect))
  change BlsG1Uncompress.ARM64.readMemoryBytes (memory s) (s.regs.get .rdi) = _
  rw [h.landing.actual.1]
  rfl

theorem key_public (p : Entry l msg dst base fast auth a) (q : Entry l msg dst base fast right b)
    (x : Arrived l msg fast base a s .validate) (y : Arrived l msg fast base b t .validate)
    (same : a.regs.get .rsp = b.regs.get .rsp) (key : publicKey l (memory a) = publicKey l (memory b)) :
    Crypto.BlsKeyValidatePoint.X86_64.SamePublic s t := by
  have eq : stack a = stack b := by simp only [stack,same]
  exact ⟨x.landing.sp.trans ((congrArg Stack.child eq).trans y.landing.sp.symm),
    x.landing.actual.1.trans y.landing.actual.1.symm,x.landing.actual.2.trans y.landing.actual.2.symm,
    x.landing.link.trans y.landing.link.symm,(x.key_bytes p).trans (key.trans (y.key_bytes q).symm)⟩

open Crypto.BlsKeyValidatePoint.X86_64 (callerAuthority fullStack workStack ParserStatic SubgroupStatic SubgroupLiterals)
open Crypto.BlsG1Uncompress.X86_64 (callerInput callerLink callerOutput)

structure KeyGrants (fast : Bool) (addr : Val) (rights : Authority) (s : Cpu) : Prop where
  code : CodeAuthority (BlsKeyValidatePoint.X86_64.bytes fast) addr rights
  image : loaded (BlsKeyValidatePoint.X86_64.bytes fast) addr s
  read : ∀ p, (fullStack s).Contains p → canonical p = true ∧ rights.readable p
  write : ∀ p, (workStack s).Contains p → canonical p = true ∧ rights.writable p
  parserPC : canonical (BlsKeyValidatePoint.X86_64.parserBase addr) = true
  subgroupPC : canonical (BlsKeyValidatePoint.X86_64.subgroupBase addr) = true
  reject : canonical (addr + 414#64) = true
  output : ∀ p, (callerOutput s).Contains p → canonical p = true ∧ rights.writable p
  returnPC : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  parser : ParserStatic fast addr rights s
  subgroup : SubgroupStatic fast addr rights s
  literals : SubgroupLiterals fast (BlsKeyValidatePoint.X86_64.subgroupBase addr) s
  inputReadonly : ∀ p, (callerInput s).Contains p → ¬rights.writable p
  linkReadonly : ∀ p, (callerLink s).Contains p → ¬rights.writable p

def KeySite (fast : Bool) (addr : Val) (auth : Authority) (s : Cpu) :=
  KeyGrants fast addr (callerAuthority fast addr s auth) s

theorem Arrived.key_call (p : Entry l msg dst base fast auth a) (h : Arrived l msg fast base a s .validate)
    (r : KeySite fast (keyBase base) auth s) :
    BlsKeyValidatePoint.X86_64.Resources fast (keyBase base) (callerAuthority fast (keyBase base) s auth) s := by
  have v := p.inputs.space
  have out : callerOutput s = stagedKey l := by rw [callerOutput,h.landing.actual.2];rfl
  have offset : fullStack s = Crypto.HMACSHA256.regionSlice (stack a).full 1184 2512 := by
    rw [fullStack,h.landing.sp]
    change Region.mk ((a.regs.get .rsp - 72#64 - 8#64) - 2504#64) 2512 =
      Region.mk ((a.regs.get .rsp - 3768#64) + 1184#64) 2512
    congr 1
    bv_omega
  have room : 1184 + 2512 ≤ (stack a).full.bytes := by change 1184+2512 ≤ 3768;decide
  refine ⟨⟨h.landing.pc,h.landing.live,r.code,r.image,?_,?_,r.read,r.write,r.parserPC,r.subgroupPC,r.reject⟩,
    ⟨?_,r.output,?_,r.returnPC⟩,r.parser,r.subgroup,r.literals,r.inputReadonly,r.linkReadonly⟩
  · rw [h.landing.sp]
    exact Nat.le_trans (by change 2504 ≤ 3688;decide) (Stack.available v.room)
  · rw [offset]
    exact Crypto.HMACSHA256.regionSlice_valid _ _ _ (Stack.valid v.room) room
  · rw [out]
    exact v.layout.staged
  · rw [offset,out]
    exact Crypto.BlsMillerLoop.Within.disjoint
      (Crypto.HMACSHA256.regionSlice_inside _ _ _ (Stack.valid v.room) room) v.layout.staged_in v.work

#print axioms Arrived.key_bytes
#print axioms key_public
#print axioms Arrived.key_call

end Crypto.BlsCoreVerify.X86_64.Stages
