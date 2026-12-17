import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVValidator
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

open Crypto.Baseline (Region Address)
open Crypto.Poly1305.RISCV64 (loaded CodeGrants)
open Crypto.KzgCellIndices.RISCV64

variable {s v u : CPU} {b : Buffers} {q : Request} {fixed : Region → Prop} {base : Address}

theorem Launch.indices (h : Launch s v u .indices base) (a : EntryData s b q fixed)
    (work : Working v b q q.m)
    (input : v.reg 10#5 = b.cellIndices.data)
    (count : v.reg 11#5 = b.request.base + 16#64)
    (code : fixed ⟨CallSite.indices.target base,32⟩)
    (ret : (CallSite.indices.link base).toNat % 2 = 0)
    (rom : loaded instructions (CallSite.indices.target base) u)
    (exec : CodeGrants instructions (CallSite.indices.target base) u)
    (rights : AccessRights b (stack s) fixed u) :
    IndexEntry b q (stack s) fixed (CallSite.indices.target base) u := by
  obtain ⟨raw,_,prepared⟩ := (h.stable a work.ready).transport work.ready work.payload
  refine ⟨work.ready,raw,h.pc,code,h.first.trans input,h.frame.align,?_,rom,exec,
    h.second.trans count,prepared work.table.complete,rights.read⟩
  change (u.reg 1#5).toNat % 2 = 0
  rw [h.link]
  exact ret

#print axioms Launch.indices
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
