import Proofs.BlsCoreVerifyPoint.PairAccess
import Proofs.BlsCoreVerifyPoint.ARMPairResult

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

variable {xs : List Pair}
open Crypto.BlsPairingCheck.ARM64 (Begin Inputs Site AffineData GroupData FinalData OneData programAt)

/-- Read/write permissions, loaded images, constants and alignment at the final call. -/
structure PairSite (l : Layout) (k : Stack) (s : State) : Prop where
  access : PairAccess l k (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true)
  stackAligned : (Crypto.BlsPairingCheck.ARM64.stack s).child.toNat % 16 = 0
  placed : ∀ i, (programAt s.pc i).CodeLoaded s.mem
  links : ∀ site : Site, (site.linkValue s.pc).toNat % 4 = 0
  aligned : s.spAligned = true
  returnAligned : (s.readReg64 .lr).toNat % 4 = 0
  affine : AffineData s l.check
  group : GroupData s l.check
  final : FinalData s l.check
  one : OneData s l.check

theorem PairInput.begin (p : Entry l msg dst base a) (h : PairInput l msg base a s xs)
    (r : PairSite l (stack a) s) : Begin s := by
  have v := p.inputs.space
  have d : 3856 ≤ (stack a).depth := Nat.le_refl _
  have land := h.arrived.landing
  refine ⟨?_,r.placed,?_,r.stackAligned,land.live,r.links,r.aligned,⟨r.returnAligned⟩⟩
  · rw [h.buffers_eq,h.stack_eq]
    exact r.access.check v d
  · change 3856 ≤ (s.sp).toNat
    rw [land.sp]
    exact Stack.available v.room

theorem PairInput.inputs (h : PairInput l msg base a s xs) (r : PairSite l (stack a) s) :
    Inputs s (Crypto.BlsPairingCheck.ARM64.buffers s) xs := by
  rw [h.buffers_eq]
  exact ⟨⟨h.input,r.affine,r.group⟩,r.final,r.one⟩

#print axioms PairInput.begin
#print axioms PairInput.inputs

end Crypto.BlsCoreVerifyPoint.ARM64.Stages
