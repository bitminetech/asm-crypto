import Proofs.BlsCoreVerify.X86KeyNative
import Proofs.BlsCoreVerify.X86NegFixed
import Proofs.BlsCoreVerify.X86Close
import Proofs.BlsCoreVerify.X86PairRoute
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


open Crypto.X86_64.SHA (stablePlatform)
open Crypto.BlsXmd.X86_64 (stable_of_platform)

def Fixed (s t : Cpu) := stablePlatform t = stablePlatform s

inductive Journey (base : Val) (auth : Authority) (g : Grant l.hash ctx top)
    (msg : Input l.hash l.msg) (dst : Input l.hash DST) : Cpu → List Event → Cpu → Prop where
  | wrapper {s t e} (run : LinkedReplay (profileWrapperFamily hasADX base) auth s e t) :
      Journey base auth g msg dst s e t
  | parse {s t e} {k : Stack} (topEq : top = savedAt k.child 56)
      (landing : Landing l msg k hasADX base .parse s)
      (run : ParseRun hasADX (parserBase hasADX base) auth s e t) : Journey base auth g msg dst s e t
  | group {s t e} {k : Stack} (topEq : top = savedAt k.child 56)
      (landing : Landing l msg k hasADX base .group s)
      (run : GroupRun hasADX (groupBase hasADX base) auth s e t) : Journey base auth g msg dst s e t
  | validate {s t e} {k : Stack} (topEq : top = savedAt k.child 56)
      (landing : Landing l msg k hasADX base .validate s)
      (run : KeyRun hasADX (keyBase base) auth s e t) : Journey base auth g msg dst s e t
  | negate {s t e} {k : Stack} (topEq : top = savedAt k.child 56)
      (landing : Landing l msg k hasADX base .negate s)
      (run : NegRun hasADX (negBase hasADX base) auth s e t) : Journey base auth g msg dst s e t
  | hash {s t e} (start : Crypto.BlsHashToG2Point.X86_64.Stages.Initial (hashBase hasADX base) auth g msg dst s)
      (run : Crypto.BlsHashToG2Point.X86_64.Stages.Serial (hashBase hasADX base) auth g msg dst s e t)
      (out : Crypto.BlsHashToG2Point.X86_64.Stages.Outcome l.hash s t) :
      Journey base auth g msg dst s e t
  | pairing {s t e xs} (pos : s.rip = CallSite.pair.target hasADX base)
      (run : Crypto.BlsPairingCheck.X86_64.Path s auth s e t)
      (out : Crypto.BlsPairingCheck.X86_64.Outcome s t xs) :
      Journey base auth g msg dst s e t
  | append {s u t e f} (left : Journey base auth g msg dst s e u) (right : Journey base auth g msg dst u f t) :
      Journey base auth g msg dst s (e ++ f) t

theorem Journey.fixed {e} (h : Journey base auth g msg dst s e t) : Fixed s t := by
  induction h with
  | wrapper r => exact stable_of_platform r.keeps_platform
  | parse _ _ r => exact stable_of_platform r.run.keeps_platform
  | group _ _ r => exact stable_of_platform r.run.platform
  | validate _ _ r => exact stable_of_platform r.platform
  | negate _ _ r => exact stable_of_platform r.fixed
  | hash _ _ z => exact z.platform
  | pairing _ path _ => exact stable_of_platform path.platform
  | append _ _ a b => exact Eq.trans b a

#print axioms Journey.fixed

end Crypto.BlsCoreVerify.X86_64.Stages
