import Proofs.BlsCoreVerifyPoint.X86Setup
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.X86_64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : Cpu} {fast : Bool} {auth right : Authority}

open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice_valid)
open Crypto.BlsMillerLoop (flip)
open Crypto.BlsHashToG2Point (Footprint savedAt)
open Crypto.BlsXmd.X86_64 (Context rd wr)
open Crypto.BlsHashToG2Point.X86_64 (Grant)
open Crypto.BlsHashToG2Point.X86_64.Stages (Supply HashImage Initial Inputs ReturnSlot callerLink)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]

variable {top : Val} {ctx : Context} {g : Grant l.hash ctx top}

open Crypto.BlsHashToG2Point.X86_64.Stages (suffixBound serial_pair)

structure CachedResources (l : Layout) (msg : Input l.hash l.msg) (dst : Input l.hash DST)
    (base : Val) (auth : Authority) (g : Grant l.hash ctx top) (a : Cpu) : Prop where
  literal : dst.region.base = base + BitVec.ofInt 64 x86DstDelta
  link : Link l a
  save : ∀ i < 6, ∀ p, DataByte ⟨true, a.regs.get .rsp - BitVec.ofNat 64 (8 * (i+1)),8⟩ p →
    canonical p = true ∧ auth.writable p
  restore : ∀ i ≤ 6, ∀ p, DataByte ⟨false, (stack a).body + 24#64 + BitVec.ofNat 64 (8 * i),8⟩ p →
    canonical p = true ∧ auth.readable p
  push : ∀ p, DataByte ⟨true,(stack a).child,8⟩ p → canonical p = true ∧ auth.writable p
  output : ∀ p, DataByte ⟨true,l.valid,8⟩ p → canonical p = true ∧ auth.writable p
  header : ∀ p, DataByte ⟨true,l.work.base,8⟩ p → canonical p = true ∧ auth.writable p
  test : ∀ p, DataByte ⟨false,(stack a).body,8⟩ p → canonical p = true ∧ auth.readable p
  failed : canonical (base+671#64) = true
  targets : ∀ site : CallSite, canonical (site.target hasADX base) = true
  code : CodeAuthority (bytes hasADX) base auth
  image : ∀ s, Effect l (stack a) (memory a) (memory s) → loaded (bytes hasADX) base s
  topEq : top = savedAt (stack a).child 56
  materials : Materials l base auth a
  parse : ParserSite hasADX (parserBase hasADX base) auth (launch hasADX a)
  group : ∀ {s}, Arrived l msg hasADX base a s .group →
    GroupSite (groupBase hasADX base) auth s
  negate : ∀ {s}, Arrived l msg hasADX base a s .negate →
    NegSite hasADX (negBase hasADX base) auth s
  hash : ∀ {s}, Arrived l msg hasADX base a s .hash →
    HashSite l msg dst (hashBase hasADX base) auth g s
  pair : ∀ {s}, Arrived l msg hasADX base a s .pair → PairSite l (stack a) auth s

theorem CachedResources.setup (p : CachedResources l msg dst base auth g a)
    (inputs : Arguments l (stack a) msg dst) (data : Contents l msg dst (memory a))
    (regs : EntryRegs l msg base a)
    (valid : BlsG1Neg.Valid (BlsG1Double.readPoint (memory a) l.point)) :
    Setup l msg dst base auth g a := by
  have e : Entry l msg dst base hasADX auth a :=
    ⟨inputs,data,regs,valid,p.literal,p.link,p.save,p.restore,p.push,p.output,p.header,p.test,p.failed,p.targets,p.code,p.image⟩
  exact ⟨e,p.topEq,p.materials,p.parse,p.group,p.negate,p.hash,p.pair⟩

#print axioms CachedResources.setup

end Crypto.BlsCoreVerifyPoint.X86_64.Stages
