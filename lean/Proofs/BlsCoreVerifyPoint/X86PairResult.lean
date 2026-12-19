import Proofs.BlsCoreVerifyPoint.X86PairSite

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

open Crypto.BlsSkToPk.X86_64 (WordGrants)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.BlsSkToPk (Literals install)

variable {c : Chunk}

open Crypto.BlsPairingCheck (Pair)
open Crypto.BlsPairingCheck.X86_64 (Path Outcome)

variable {xs : List Pair}

theorem pair_returns (z : Outcome s t xs) : ReturnedTo s t :=
  ⟨z.link,z.stack,z.saved 0,z.saved 1,z.saved 2,z.saved 3,z.saved 4,z.live⟩

open Crypto.BlsG2Double.X86_64 (FeatureProfile)
variable [FeatureProfile]

theorem pair_access {e} (_path : Path s auth s e t) : Retained (memory s) (memory t) :=
  Crypto.BlsHashToG2Point.X86_64.Stages.byte_retained _ _

theorem PairInput.finish (p : Entry l msg dst base fast auth a) (h : PairInput l msg fast base a s xs)
    {e} (path : Path s auth s e t) (out : Outcome s t xs) : AtExit l msg base a t := by
  obtain ⟨regs,pc⟩ := h.arrived.landing.resume (pair_returns out)
  have f := out.frame
  have v := out.value
  rw [h.buffers_eq,h.stack_eq] at f
  rw [h.buffers_eq,← h.packetEq] at v
  have trail := Trail.pair p.inputs.space (by change 16 ≤ 72;decide)
    (by change 3688 ≤ 3688;decide) (pair_access path) f
  exact ⟨⟨regs,pc,h.arrived.trail.trans trail⟩,h.data.result v⟩

#print axioms pair_returns
#print axioms pair_access
#print axioms PairInput.finish

end Crypto.BlsCoreVerifyPoint.X86_64.Stages
