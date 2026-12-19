import Proofs.BlsCoreVerify.RISCVKeySite
import Proofs.BlsCoreVerify.RISCVNegFixed
import Proofs.BlsCoreVerify.RISCVClose
import Proofs.BlsCoreVerify.RISCVPlatform
import Proofs.BlsCoreVerify.RISCVPairRoute
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerify.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerify.RISCV64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.BlsCoreVerify.Image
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


open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents Observation)

inductive Journey (base : Addr) (sc : BorrowScope) (g : Grant l.hash ctx top)
    (msg : Input l.hash l.msg) (dst : Input l.hash DST) : CPU → List (List Observation) → CPU → Prop where
  | wrapper {s t e} (code : CodeLoadedAt base s) (run : Replay base s e t) :
      Journey base sc g msg dst s (nativeEvents e) t
  | parse {s t e} {k : Stack} (topEq : top = savedAt k.child 112)
      (landing : Landing l msg k base .parse s)
      (run : ParseRun (parserBase base) s e t) : Journey base sc g msg dst s (nativeEvents e) t
  | group {s t e} {k : Stack} (topEq : top = savedAt k.child 112)
      (landing : Landing l msg k base .group s)
      (run : GroupRun (groupBase base) s e t) : Journey base sc g msg dst s (nativeEvents e) t
  | negate {s t e} {k : Stack} (topEq : top = savedAt k.child 112)
      (landing : Landing l msg k base .negate s)
      (run : NegRun (negBase base) s e t) : Journey base sc g msg dst s (nativeEvents e) t
  | hash {s t e} (start : Crypto.BlsHashToG2Point.RISCV64.Stages.Initial (hashBase base) sc g msg dst s)
      (run : Crypto.BlsHashToG2Point.RISCV64.Stages.Serial (hashBase base) sc g msg dst s e t)
      (out : Crypto.BlsHashToG2Point.RISCV64.Stages.Outcome l.hash s t) :
      Journey base sc g msg dst s (nativeEvents e) t
  | pairing {s t e xs} (pos : s.pc = base + BitVec.ofInt 64 CallSite.pair.delta)
      (run : Crypto.BlsPairingCheck.RISCV64.Path s sc s e t)
      (out : Crypto.BlsPairingCheck.RISCV64.Outcome s t xs) :
      Journey base sc g msg dst s e t
  | append {s u t e f} (left : Journey base sc g msg dst s e u) (right : Journey base sc g msg dst u f t) :
      Journey base sc g msg dst s (e ++ f) t

theorem Journey.fixed {e} (h : Journey base sc g msg dst s e t) : BlsXmd.RISCV64.Plain s t := by
  induction h with
  | wrapper code r => exact ⟨(r.platform code).1,(r.platform code).2⟩
  | parse _ _ r => exact ⟨r.fixed _ (by decide),r.fixed _ (by decide)⟩
  | group _ _ r => exact ⟨r.platform.1,r.platform.2⟩
  | negate _ _ r => exact r.fixed
  | hash _ _ z => exact z.abi.toPlain
  | pairing _ _ z => exact ⟨z.platform.1,z.platform.2⟩
  | append _ _ a b => exact a.trans b

#print axioms Journey.fixed

end Crypto.BlsCoreVerify.RISCV64.Stages
