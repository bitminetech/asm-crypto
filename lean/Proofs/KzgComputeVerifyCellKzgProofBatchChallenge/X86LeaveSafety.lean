import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86LeaveTrace
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

open Crypto.Baseline (Address Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Environment)
open Crypto.X86_64.Linked (LinkedSchedule)

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (AccessEvent EnvironmentAccess)
open Crypto.X86_64 (platformState byteView_write64)

open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.Kzg.FrInverse.X86_64 (return_public return_grants)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace observes_eq)
open Crypto.X86_64 (savedReg)

variable {base : Address} {s u v w : Cpu} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {auth : Authority} {adx : Bool}
variable {r d : Runtime base b q fixed adx auth} {tick : Nat} {es : Trace}

variable {x y z t : Point} {site : ReturnSite}

namespace ReturnSite

open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted)

private theorem convert {code : List Instr} (g : DataGrants auth code u) :
    Grants auth code u := by
  induction code generalizing u with
  | nil => trivial
  | cons i rest ih => exact ⟨g.1,ih g.2⟩

theorem verified (ctx : IndexMark.Context base b (stack s) fixed u)
    (a : EntryData s b q fixed) (h : FinishReady s u) (pos : Located base (.leave site) u) :
    ctx.Checked ((Block.leave site).trace u) ((Block.leave site).eval u) := by
  have rights (j : Nat) (_ : 0 ≤ j) (aligned : j % 8 = 0) (fit : j + 8 ≤ 0 + 56) :
      DataPermitted ctx.auth ⟨false,(spill s).base + BitVec.ofNat 64 j,8⟩ := by
    by_cases ok : j + 8 ≤ 48
    · exact ctx.rights.word a.spill_valid (fun p hit => .inr (.inl (a.spill_inside p hit))) j ok
    · have endAt : j = 48 := by omega
      subst j
      have addr : (spill s).base + BitVec.ofNat 64 48 = (linkSlot s).base + BitVec.ofNat 64 0 := by
        rw [spill,linkSlot];dsimp;bv_omega
      rw [addr]
      exact ctx.rights.word (a.regions.constantsValid _ a.link)
        (fun p hit => .inl (.inr ⟨_,a.link,hit⟩)) 0 (Nat.le_refl _)
  have ready := (site.prepare h).1
  have tail : Grants ctx.auth finish (site.prepared u) := by
    rw [finish_code]
    apply convert
    refine return_grants (spill s).base 0 _ _ ready.live ?_ (by decide) rights
    rw [ready.stack,spill];dsimp;bv_omega
  refine ctx.block pos ?_ (site.returned h).2.2.2.1
  rw [Block.code,site.split_code]
  cases site <;> first | exact tail | exact ⟨⟨[],rfl,by simp⟩,tail⟩

#print axioms verified
end ReturnSite
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
