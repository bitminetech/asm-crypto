import Proofs.BlsCoreVerify.X86Journey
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

structure Same (l : Layout) (a b : Cpu) : Prop where
  sp : a.regs.get .rsp = b.regs.get .rsp
  key : publicKey l (memory a) = publicKey l (memory b)
  sig : wire l (memory a) = wire l (memory b)

/-- Caller-provided image placement, literal tables and memory grants at the six call sites. -/
structure Setup (l : Layout) (msg : Input l.hash l.msg) (dst : Input l.hash DST)
    (base : Val) (auth : Authority) (g : Grant l.hash ctx top) (a : Cpu) : Prop where
  entry : Entry l msg dst base hasADX auth a
  topEq : top = savedAt (stack a).child 56
  materials : Materials l base auth a
  parse : ParserSite hasADX (parserBase hasADX base) auth (launch hasADX a)
  group : ∀ {s}, Arrived l msg hasADX base a s .group →
    GroupSite (groupBase hasADX base) auth s
  validate : ∀ {s}, Arrived l msg hasADX base a s .validate →
    KeySite hasADX (keyBase base) auth s
  negate : ∀ {s}, Arrived l msg hasADX base a s .negate →
    NegSite hasADX (negBase hasADX base) auth s
  hash : ∀ {s}, Arrived l msg hasADX base a s .hash →
    HashSite l msg dst (hashBase hasADX base) auth g s
  pair : ∀ {s}, Arrived l msg hasADX base a s .pair → PairSite l (stack a) auth s

theorem Setup.group_site (p : Setup l msg dst base auth g a)
    (h : Progress l msg base a s CallSite.group.start) :
    GroupSite (groupBase hasADX base) auth (entered hasADX .group s) :=
  p.group (h.arrive p.entry .group).1

theorem Setup.key_site (p : Setup l msg dst base auth g a)
    (h : Progress l msg base a s CallSite.validate.start) :
    KeySite hasADX (keyBase base) auth (entered hasADX .validate s) :=
  p.validate (h.arrive p.entry .validate).1

#print axioms Setup.group_site
#print axioms Setup.key_site

end Crypto.BlsCoreVerify.X86_64.Stages
