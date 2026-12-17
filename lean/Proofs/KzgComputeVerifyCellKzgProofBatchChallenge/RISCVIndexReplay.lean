import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVIndexSafety
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

open Crypto.Baseline (Address Region Authority)
open Crypto.RISCV64.Linked (Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)

namespace IndexMark
variable {s u : CPU} {b : Buffers} {q : Request} {base : Address}
  {stk : Region} {fixed : Region → Prop} {labels : List (IndexMark q)}

theorem Recorded.replay (h : Recorded base b q s labels u)
    (v : b.Valid q) (code : Loaded (images base) s.mem) (exec : CodeGrants riscvInstructions base s)
    (rights : AccessRights b stk fixed s)
    (rom : ∀ j < 582, (ownership b stk fixed).protected (base + BitVec.ofNat 64 j)) :
    let es := labels.flatMap (publicEvents b base (s.reg 2#5))
    ReplayAt base s es u ∧ Allowed (ownership b stk fixed) es ∧ es.length ≤ labels.length * 32 := by
  dsimp only
  obtain ⟨ys,path,obs,bound,detail⟩ := h.observation
  refine ⟨?_,?_,by rwa [obs] at bound⟩
  · rw [← obs]
    apply path_replay path
    intro block t seen
    obtain ⟨mem,_,j,eq,step⟩ := detail (block,t) seen
    change block = j.block at eq
    change t.mem = s.mem at mem
    have access : AccessRights b stk fixed t := by
      constructor <;> rw [mem]
      · exact rights.read
      · exact rights.write
    rw [eq]
    exact ⟨by rw [mem];exact code,⟨exec.align,by rw [mem];exact exec.executable⟩,grants access j step.2.1⟩
  · intro e hit
    obtain ⟨j,_,member⟩ := List.mem_flatMap.mp hit
    exact within rom v _ j e member

#print axioms Recorded.replay
end IndexMark
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
