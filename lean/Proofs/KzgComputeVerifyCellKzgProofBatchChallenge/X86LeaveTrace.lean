import Proofs.KzgFrInverse.X86ReturnSupport
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Body
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Front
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

private theorem translated (code : List Instr) (s : Cpu) : parentTrace code s = publicEvents code s := by
  induction code generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [parentTrace,publicEvents,observes_eq,ih]


private theorem finish_same (a : FinishReady s u) (c : FinishReady v w)
    (atPC : u.rip = w.rip) (level : u.regs.get .rsp = w.regs.get .rsp) :
    parentTrace finish u = parentTrace finish w := by
  rw [finish_code]

  rw [translated,translated]
  exact return_public _ a.live c.live atPC level

theorem trace_same (site : ReturnSite) (a : FinishReady s u) (c : FinishReady v w)
    (atPC : u.rip = w.rip) (level : u.regs.get .rsp = w.regs.get .rsp) :
    (Block.leave site).trace u = (Block.leave site).trace w := by
  have eq : (site.prepared u).rip = (site.prepared w).rip ∧
      (site.prepared u).regs.get .rsp = (site.prepared w).regs.get .rsp := by
    cases site <;> simp only [prepared,put,execute,List.foldl_cons,List.foldl_nil]
    all_goals first
      | exact ⟨atPC,level⟩
      | rw [Crypto.Kzg.Challenge.X86_64.move_imm_d _ _ _ _ a.live,
          Crypto.Kzg.Challenge.X86_64.move_imm_d _ _ _ _ c.live]
        exact ⟨congrArg (· + 5#64) atPC,level⟩
  have same := finish_same (site.prepare a).1 (site.prepare c).1 eq.1 eq.2
  rw [Block.trace,Block.trace,Block.code,site.split_code]
  cases site
  all_goals first | exact same | refine congrArg₂ List.cons ?_ same

  all_goals
    change (u.rip,_,[]) = (w.rip,_,[])
    rw [atPC]

#print axioms trace_same
end ReturnSite
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
