import Proofs.BlsKeyValidatePoint.ARMPlatform
import Proofs.BlsCoreVerify.ARMKeyNative
import Proofs.BlsCoreVerify.ARMNegFixed
import Proofs.BlsCoreVerify.ARMClose
import Proofs.BlsCoreVerify.ARMPairRoute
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


inductive Journey (base : Address) (g : Grant l.hash ctx top)
    (msg : Input l.hash l.msg) (dst : Input l.hash DST) : State → List InstructionObservation → State → Prop where
  | wrapper {s t e} (run : LinkedExecution (imageAt base) s e t) :
      Journey base g msg dst s e t
  | parse {s t e} (run : ParseRun (parserBase base) s e t) : Journey base g msg dst s e t
  | group {s t e} (run : GroupRun (groupBase base) s e t) : Journey base g msg dst s e t
  | validate {s t e} (run : KeyRun (keyBase base) s e t) : Journey base g msg dst s e t
  | negate {s t e} (run : NegRun (negBase base) s e t) : Journey base g msg dst s e t
  | hash {s t e} (start : Crypto.BlsHashToG2Point.ARM64.Stages.Initial (hashBase base) g msg dst s)
      (run : Crypto.BlsHashToG2Point.ARM64.Stages.Serial (hashBase base) g msg dst s e t)
      (out : Crypto.BlsHashToG2Point.ARM64.Stages.Outcome l.hash ctx s t) :
      Journey base g msg dst s e t
  | pairing {s t e xs} (pos : s.pc = base + BitVec.ofInt 64 CallSite.pair.delta)
      (run : Crypto.BlsPairingCheck.ARM64.Path s.pc s e t)
      (out : Crypto.BlsPairingCheck.ARM64.Outcome s t xs) :
      Journey base g msg dst s e t
  | append {s u t e f} (left : Journey base g msg dst s e u) (right : Journey base g msg dst u f t) :
      Journey base g msg dst s (e ++ f) t

theorem Journey.fixed {e} (h : Journey base g msg dst s e t) : Fixed ctx.image.fast s t := by
  induction h with
  | wrapper r => exact Fixed.of_full (wrapper_platform r)
  | parse r => exact Fixed.of_full (BlsG2Uncompress.ARM64.path_platform r.run)
  | group r => exact Fixed.of_full r.platform
  | validate r => exact Fixed.of_full (BlsKeyValidatePoint.ARM64.path_platform r)
  | negate r => exact r.fixed
  | hash _ _ z => exact ⟨congrFun z.abi.nonvolatile 0,z.abi.vectors,z.abi.scalar,z.abi.fpsr,z.abi.threadPointer⟩
  | pairing _ _ z =>
    exact ⟨congrFun z.abi.nonvolatile 0,BlsXmd.ARM64.vector_registers z.abi.vectors,
      fun _ => z.abi.vectors,z.abi.fpsr,z.abi.threadPointer⟩
  | append _ _ a b => exact a.trans b

#print axioms Journey.fixed

end Crypto.BlsCoreVerify.ARM64.Stages
