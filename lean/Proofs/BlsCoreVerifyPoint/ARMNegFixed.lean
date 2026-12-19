import Proofs.BlsCoreVerifyPoint.ARMNegNative
import Proofs.BlsCoreVerifyPoint.ARMExit

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.ARM64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : State}

open Crypto.BlsG1Neg.ARM64 (WordGrants pairEventsSeries)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.BlsSkToPk (Literals install)

variable {c : Chunk}


variable {fast : Bool}

theorem NegRun.fixed {e} (h : NegRun base s e t) : Fixed fast s t := by
  obtain ⟨r,rfl,_,_,_,_,_,rfl⟩ := h
  obtain ⟨v,f,d,j⟩ := (BlsG1Neg.ARM64Actual.serial_result r).platform
  exact ⟨j,BlsXmd.ARM64.vector_registers v,fun _ => v,f,d⟩

#print axioms NegRun.fixed

end Crypto.BlsCoreVerifyPoint.ARM64.Stages
