import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86HeldFrame
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Invoked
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

variable {base : Address} {s u v w : Cpu} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {auth : Authority} {adx : Bool}

namespace Iteration
variable {i : Fin (j.size q)} {es : Record} {tick : Nat}
theorem Invoked.held (a : EntryData s b q fixed) (l : Launch s v u j.site.call base)
    {env : Crypto.X86_64.Environment (ownership b (stack s) fixed)}
    (actual : Invoked base adx auth a.regions env tick u j i es w) :
    HeldFrame s b u w := by
  cases actual with
  | commit h run | proof h run =>
    refine ⟨?_,(PointEntry.stable h a.regions env tick run).output,
      run.result.platform⟩
    intro p hit
    apply Crypto.BlsKeyValidatePoint.X86_64.byteView_cells
    refine PointEntry.keeps h a.regions env tick run p (.inr (.inl (a.spill_inside p hit))) ?_
    rintro (st|dest)
    · exact l.frame.separate 2568 (by decide) p ⟨st,hit⟩
    · exact a.regions.stackStorage p ⟨a.spill_inside p hit,h.point_inside p dest⟩
  | cell h run =>
    refine ⟨?_,run.stable.output,
      run.result.platform⟩
    intro p hit
    apply Crypto.BlsKeyValidatePoint.X86_64.byteView_cells
    refine run.keeps p (.inr (.inl (a.spill_inside p hit))) ?_
    rintro (st|dest)
    · exact l.frame.separate 200 (by decide) p ⟨st,hit⟩
    · exact a.regions.stackStorage p ⟨a.spill_inside p hit,h.work p dest⟩

#print axioms Invoked.held
end Iteration
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
