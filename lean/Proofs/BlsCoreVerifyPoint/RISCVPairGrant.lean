import Proofs.BlsCoreVerifyPoint.PairAccess
import Proofs.BlsCoreVerifyPoint.RISCVPairResult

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


open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.BlsSkToPk (Literals install)

variable {c : Chunk}

open Crypto.BlsPairingCheck (Pair)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
variable {sc rc : BorrowScope}

variable {xs : List Pair}
open Crypto.BlsPairingCheck.RISCV64 (Begin Inputs Site AffineData GroupData FinalData OneData Placed CodeFixed)

/-- Read/write permissions, loaded images, constants and alignment at the final call. -/
structure PairSite (l : Layout) (k : Stack) (sc : BorrowScope) (s : CPU) : Prop where
  access : PairAccess l k (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true)
  stackAligned : (Crypto.BlsPairingCheck.RISCV64.stack s).child.toNat % 16 = 0
  placed : Crypto.BlsPairingCheck.RISCV64.Placed s s
  code : CodeFixed l.check s
  perm : ScopedPermissions sc s.mem
  links : ∀ site : Site, (site.linkValue s.pc).toNat % 2 = 0
  returnAligned : (s.reg 1).toNat % 2 = 0
  affine : AffineData s sc l.check
  group : GroupData s sc l.check
  final : FinalData s sc l.check
  one : OneData s sc l.check

theorem PairInput.begin (p : Entry l msg dst base a) (h : PairInput l msg base a s xs)
    (r : PairSite l (stack a) sc s) : Begin s sc := by
  have v := p.inputs.space
  have d : 3952 ≤ (stack a).depth := Nat.le_refl _
  have land := h.arrived.landing
  refine ⟨?_,r.placed,?_,r.stackAligned,?_,r.perm,r.links,⟨r.returnAligned⟩⟩
  · rw [h.buffers_eq,h.stack_eq]
    exact r.access.check v d
  · change 3952 ≤ (s.reg 2#5).toNat
    rw [land.sp]
    exact Stack.available v.room
  · rw [h.buffers_eq];exact r.code

theorem PairInput.inputs (h : PairInput l msg base a s xs) (r : PairSite l (stack a) sc s) :
    Inputs s sc (Crypto.BlsPairingCheck.RISCV64.buffers s) xs := by
  rw [h.buffers_eq]
  exact ⟨⟨h.input,r.affine,r.group⟩,r.final,r.one⟩

#print axioms PairInput.begin
#print axioms PairInput.inputs

end Crypto.BlsCoreVerifyPoint.RISCV64.Stages
