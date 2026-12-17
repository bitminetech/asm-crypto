import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86IndexSafety
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

open Crypto.Baseline (Address Region Authority)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)

namespace IndexMark
variable {s u : Cpu} {b : Buffers} {q : Request} {base : Address}
  {stk : Region} {fixed : Region → Prop} {labels : List (IndexMark q)}

theorem Recorded.replay (h : Recorded base b q s labels u)
    {auth : Authority} (code : loaded x86Instructions base s)
    (text : CodeAuthority x86Instructions base auth)
    (rights : AccessRights b stk fixed auth) (scope : ScopedAuthority (ownership b stk fixed) auth)
    (st : ∀ p, (locals s).Contains p → stk.Contains p) :
    let es := labels.flatMap (publicEvents b base (s.regs.get .rsp))
    ReplayAt base auth s es u ∧ Allowed (ownership b stk fixed) es ∧ es.length ≤ labels.length * 32 := by
  dsimp only
  obtain ⟨ys,path,obs,bound,detail⟩ := h.observation
  rw [← obs]
  have replay : ReplayAt base auth s (Walk.trace Block.trace ys) u := by
    apply path_replay path text
    intro block t seen
    obtain ⟨mem,sp,j,eq,step⟩ := detail (block,t) seen
    change block = j.block at eq
    change t.mem = s.mem at mem
    change t.regs.get .rsp = s.regs.get .rsp at sp
    have localEq : locals t = locals s := by rw [locals,locals,sp]
    rw [eq]
    refine ⟨?_,grants rights (by rw [localEq];exact st) j step.2.1,step.2.2.live⟩
    unfold loaded
    rw [mem]
    exact code
  exact ⟨replay,replay.borrowed_accesses scope,bound⟩

#print axioms Recorded.replay
end IndexMark
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
