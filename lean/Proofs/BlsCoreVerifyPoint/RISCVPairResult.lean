import Proofs.BlsPairingCheck.RISCVPermissions
import Proofs.BlsCoreVerifyPoint.RISCVPairSite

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
open Crypto.BlsPairingCheck.RISCV64 (Path Outcome)

variable {xs : List Pair}

theorem pair_returns (z : Outcome s t xs) : ReturnedTo s t :=
  ⟨z.link,z.stack,z.saved 2,z.saved 3,z.saved 4,z.saved 5,z.saved 6⟩


open Crypto.Baseline (BorrowScope)
variable {sc : BorrowScope}

theorem readable_span {m n : Arm64.Memory}
    (single : ∀ p, m.canRead p 1 = true → n.canRead p 1 = true) :
    ∀ p k, m.canRead p k = true → n.canRead p k = true := by
  intro p k
  induction k generalizing p with
  | zero => intro; rfl
  | succ k ih =>
    intro h
    have split (u : Arm64.Memory) :
        u.canRead p (k+1) = true ↔ u.canRead p 1 = true ∧ u.canRead (p+1#64) k = true := by
      simp only [Arm64.Memory.canRead,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,Bool.and_eq_true]
      tauto
    obtain ⟨x,y⟩ := (split m).mp h
    exact (split n).mpr ⟨single _ x,ih _ y⟩

theorem pair_access {e} (path : Path s sc s e t) : Retained (memory s) (memory t) :=
  ⟨funext path.permissions,readable_span path.read⟩

theorem PairInput.finish (p : Entry l msg dst base a) (h : PairInput l msg base a s xs)
    {e} (path : Path s sc s e t) (out : Outcome s t xs) : AtExit l msg base a t := by
  obtain ⟨regs,pc⟩ := h.arrived.landing.resume (pair_returns out)
  have f := out.frame
  have v := out.value
  rw [h.buffers_eq,h.stack_eq] at f
  rw [h.buffers_eq,← h.packetEq] at v
  have trail := Trail.pair p.inputs.space (by change 16 ≤ 128;decide)
    (by change 3952 ≤ 3952;decide) (pair_access path) f
  exact ⟨⟨regs,pc,h.arrived.trail.trans trail⟩,h.data.result v⟩

#print axioms pair_returns
#print axioms readable_span
#print axioms pair_access
#print axioms PairInput.finish

end Crypto.BlsCoreVerifyPoint.RISCV64.Stages
