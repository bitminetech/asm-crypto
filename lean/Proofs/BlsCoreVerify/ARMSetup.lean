import Proofs.BlsCoreVerify.ARMJourney
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerify.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerify.ARM64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.BlsCoreVerify.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : State}

open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice_valid)
open Crypto.BlsMillerLoop (flip)
open Crypto.BlsHashToG2Point (Footprint savedAt)
open Crypto.BlsXmd.ARM64 (Context)
open Crypto.BlsHashToG2Point.ARM64 (Grant)
open Crypto.BlsHashToG2Point.ARM64.Stages (Supply HashImage Initial Inputs)

variable {top : Address} {ctx : Context} {g : Grant l.hash ctx top}

open Crypto.BlsHashToG2Point.ARM64.Stages (suffixBound serial_pair)

structure Same (l : Layout) (a b : State) : Prop where
  sp : a.sp = b.sp
  link : a.readReg64 .lr = b.readReg64 .lr
  key : publicKey l (memory a) = publicKey l (memory b)
  sig : wire l (memory a) = wire l (memory b)

/-- Caller-provided image placement, literal tables and memory grants at the six call sites. -/
structure Setup (l : Layout) (msg : Input l.hash l.msg) (dst : Input l.hash DST)
    (base : Address) (g : Grant l.hash ctx top) (a : State) : Prop where
  entry : Entry l msg dst base a
  materials : Materials l base a
  parse : ParserSite (parserBase base) (launch a)
  group : ∀ {s}, Arrived l msg base a s .group →
    GroupSite (groupBase base) s
  validate : ∀ {s}, Arrived l msg base a s .validate →
    KeySite (keyBase base) s
  negate : ∀ {s}, Arrived l msg base a s .negate →
    NegSite (negBase base) s
  hash : ∀ {s}, Arrived l msg base a s .hash →
    HashSite l msg dst (hashBase base) g s
  pair : ∀ {s}, Arrived l msg base a s .pair → PairSite l (stack a) s

theorem Setup.group_site (p : Setup l msg dst base g a)
    (h : Progress l msg base a s CallSite.group.start) :
    GroupSite (groupBase base) (entered .group s) :=
  p.group (h.arrive p.entry .group).1

theorem Setup.key_site (p : Setup l msg dst base g a)
    (h : Progress l msg base a s CallSite.validate.start) :
    KeySite (keyBase base) (entered .validate s) :=
  p.validate (h.arrive p.entry .validate).1

#print axioms Setup.group_site
#print axioms Setup.key_site

end Crypto.BlsCoreVerify.ARM64.Stages
