import Proofs.BlsCoreVerifyPoint.ARMPairSite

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

open Crypto.BlsPairingCheck (Pair)
open Crypto.BlsPairingCheck.ARM64 (Path Outcome)

variable {xs : List Pair}

theorem pair_returns (z : Outcome s t xs) : ReturnedTo s t :=
  ⟨z.link,z.abi.stack,congrFun z.abi.nonvolatile 1,congrFun z.abi.nonvolatile 2,congrFun z.abi.nonvolatile 3,congrFun z.abi.nonvolatile 4,congrFun z.abi.nonvolatile 5,z.live⟩

theorem pair_access {e} (path : Path s.pc s e t) : Retained (memory s) (memory t) :=
  ⟨funext path.keeps_permissions,Crypto.BlsPairingCheck.ARM64.keep_read path⟩

theorem PairInput.finish (p : Entry l msg dst base a) (h : PairInput l msg base a s xs)
    {e} (path : Path s.pc s e t) (out : Outcome s t xs) : AtExit l msg base a t := by
  obtain ⟨regs,pc⟩ := h.arrived.landing.resume (pair_returns out)
  have f := out.frame
  have v := out.value
  rw [h.buffers_eq,h.stack_eq] at f
  rw [h.buffers_eq,← h.packetEq] at v
  have trail := Trail.pair p.inputs.space (by change 16 ≤ 112;decide)
    (by change 3856 ≤ 3856;decide) (pair_access path) f
  exact ⟨⟨regs,pc,h.arrived.trail.trans trail⟩,h.data.result v⟩

#print axioms pair_returns
#print axioms pair_access
#print axioms PairInput.finish

end Crypto.BlsCoreVerifyPoint.ARM64.Stages
