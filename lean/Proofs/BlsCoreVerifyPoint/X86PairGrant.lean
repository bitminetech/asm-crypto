import Proofs.BlsCoreVerifyPoint.PairAccess
import Proofs.BlsCoreVerifyPoint.X86PairResult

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
open Crypto.BlsMillerLoop.X86_64 (CanRead CanWrite)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]

variable {xs : List Pair}
open Crypto.BlsPairingCheck.X86_64 (Begin Inputs Site AffineData GroupData FinalData OneData Placed CodeFixed)

/-- Read/write permissions, loaded images, constants and alignment at the final call. -/
structure PairSite (l : Layout) (k : Stack) (auth : Authority) (s : Cpu) : Prop where
  access : PairAccess l k (CanRead auth) (CanWrite auth)
  stackAligned : (Crypto.BlsPairingCheck.X86_64.stack s).child.toNat % 16 = 8
  placed : Crypto.BlsPairingCheck.X86_64.Placed s s auth
  code : CodeFixed l.check s
  targets : ∀ site : Site, canonical (s.rip + BitVec.ofInt 64 site.delta) = true
  links : ∀ site : Site, canonical (site.linkValue s.rip) = true
  affine : AffineData s auth l.check
  group : GroupData s auth l.check
  final : FinalData s auth l.check
  one : OneData s auth l.check

theorem PairInput.begin (p : Entry l msg dst base hasADX auth a) (h : PairInput l msg hasADX base a s xs)
    (r : PairSite l (stack a) auth s) : Begin s auth := by
  have v := p.inputs.space
  have d : 3688 ≤ (stack a).depth := Nat.le_refl _
  have land := h.arrived.landing
  refine ⟨?_,r.placed,?_,r.stackAligned,?_,land.live,r.targets,r.links,?_⟩
  · rw [h.buffers_eq,h.stack_eq]
    exact r.access.check v d
  · change 3688 ≤ (s.regs.get .rsp).toNat
    rw [land.sp]
    exact Stack.available v.room
  · rw [h.buffers_eq];exact r.code
  · refine ⟨?_,?_,?_,?_⟩
    · rw [land.sp]
      change (stack a).returnSlot.Valid
      rw [← Stack.slice_link]
      exact HMACSHA256.regionSlice_valid _ _ _ (Stack.valid v.room) (by change 3688+8 ≤ 3768;decide)
    · rw [land.sp,h.buffers_eq,h.stack_eq]
      exact v.safe_link d
    · rw [land.sp]
      exact fun z hit => r.access.reads z (.inr (.inr (Stack.link_in v.room z hit)))
    · rw [land.link]
      exact p.failed

theorem PairInput.inputs (h : PairInput l msg fast base a s xs) (r : PairSite l (stack a) auth s) :
    Inputs s auth (Crypto.BlsPairingCheck.X86_64.buffers s) xs := by
  rw [h.buffers_eq]
  exact ⟨⟨h.input,r.affine,r.group⟩,r.final,r.one⟩

#print axioms PairInput.begin
#print axioms PairInput.inputs

end Crypto.BlsCoreVerifyPoint.X86_64.Stages
