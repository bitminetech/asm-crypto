import Proofs.BlsCoreVerifyPoint.RISCVJourney
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.RISCV64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : CPU}

open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice_valid)
open Crypto.BlsMillerLoop (flip)
open Crypto.BlsHashToG2Point (Footprint savedAt)
open Crypto.BlsXmd.RISCV64 (Context)
open Crypto.BlsHashToG2Point.RISCV64 (Grant)
open Crypto.BlsHashToG2Point.RISCV64.Stages (Supply HashImage Initial Inputs CofactorSpace)

variable {top : Addr} {ctx : Context} {g : Grant l.hash ctx top} {sc : BorrowScope}

open Crypto.BlsHashToG2Point.RISCV64.Stages (suffixBound serial_pair)

structure Same (l : Layout) (a b : CPU) : Prop where
  sp : a.reg 2#5 = b.reg 2#5
  key : BlsG1Double.readPoint (memory a) l.point = BlsG1Double.readPoint (memory b) l.point
  sig : wire l (memory a) = wire l (memory b)

/-- Caller-provided image placement, literal tables and memory grants at the five call sites. -/
structure Setup (l : Layout) (msg : Input l.hash l.msg) (dst : Input l.hash DST)
    (base : Addr) (sc : BorrowScope) (g : Grant l.hash ctx top) (a : CPU) : Prop where
  entry : Entry l msg dst base a
  topEq : top = savedAt (stack a).child 112
  materials : Materials l base a
  parse : ParserSite (parserBase base) (launch base a)
  group : ∀ {s}, Arrived l msg base a s .group →
    GroupSite (groupBase base) s
  negate : ∀ {s}, Arrived l msg base a s .negate →
    NegSite (negBase base) s
  hash : ∀ {s}, Arrived l msg base a s .hash →
    HashSite l msg dst (hashBase base) sc g s
  pair : ∀ {s}, Arrived l msg base a s .pair → PairSite l (stack a) sc s
  ram : CofactorSpace l.hash (hashBase base) top sc
  board : ∀ {s} (h : Arrived l msg base a s .group) (ok : Parsed l (wire l (memory a)) (memory s)),
    Nonempty (group_call entry h.landing ok (group h)).Environment

theorem Setup.group_site (p : Setup l msg dst base sc g a)
    (h : Progress l msg base a s CallSite.group.start) :
    GroupSite (groupBase base) (entered .group base s) :=
  p.group (h.arrive p.entry .group).1

#print axioms Setup.group_site

end Crypto.BlsCoreVerifyPoint.RISCV64.Stages
