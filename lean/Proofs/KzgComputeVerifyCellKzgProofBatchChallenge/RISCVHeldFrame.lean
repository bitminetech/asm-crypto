import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVItemSafety
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVTransfer
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

open Crypto.Baseline (Address Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64.Linked (Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.RISCV64 (MemorySchedule)
open Crypto.RISCV64.SailPort

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (AccessEvent EnvironmentAccess)
open Crypto.KzgValidateG1.RISCV64 (Event)

structure HeldFrame (s : CPU) (b : Buffers) (u v : CPU) : Prop where
  spills : Same u.mem v.mem (spill s)
  output : Same u.mem v.mem b.output
  platform : v.reg 3#5 = u.reg 3#5 ∧ v.reg 4#5 = u.reg 4#5

variable {base : Address} {s u v w : CPU} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}

theorem HeldFrame.trans (a : HeldFrame s b u v) (d : HeldFrame s b v w) :
    HeldFrame s b u w :=
  ⟨a.spills.trans d.spills,a.output.trans d.output,
    ⟨d.platform.1.trans a.platform.1,d.platform.2.trans a.platform.2⟩⟩

theorem Coupled.held (same : Coupled (ownership b (Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.stack s) fixed) u v)
    (a : EntryData s b q fixed) : HeldFrame s b u v :=
  ⟨fun p hit => same.cell p (.inr (.inl (a.spill_inside p hit))),
    fun p hit => same.cell p (.inr (.inr (.inr hit))),
    ⟨same.regs _,same.regs _⟩⟩

theorem Launch.held {c : CallSite} (l : Launch s u v c base)
    (_a : EntryData s b q fixed) : HeldFrame s b u v := by
  refine ⟨?_,?_,⟨l.gp,l.tp⟩⟩ <;> rw [l.memory] <;> exact fun _ _ => rfl

theorem HeldFrame.store (a : EntryData s b q fixed) (ready : b.Ready q) (i : Fin q.m)
    (effect : v.mem = b.insert q.m i.val u.mem)
    (fixedCPU : v.reg 3#5 = u.reg 3#5 ∧ v.reg 4#5 = u.reg 4#5) : HeldFrame s b u v := by
  refine ⟨?_,?_,fixedCPU⟩
  · rw [effect]
    exact write_away _ _ _ (ready.slot i).1 fun p hit =>
      a.regions.stackStorage p ⟨a.spill_inside p hit.2,Iteration.inside_slot ready i p hit.1⟩
  · rw [effect]
    exact write_away _ _ _ (ready.slot i).1 fun p hit =>
      ready.separate p ⟨Iteration.inside_slot ready i p hit.1,hit.2⟩

theorem HeldFrame.same (b : Buffers) (s : CPU) (mem : v.mem = u.mem)
    (platform : v.reg 3#5 = u.reg 3#5 ∧ v.reg 4#5 = u.reg 4#5) : HeldFrame s b u v := by
  refine ⟨?_,?_,platform⟩ <;> rw [mem] <;> exact fun _ _ => rfl

#print axioms HeldFrame.store
#print axioms Coupled.held
#print axioms Launch.held
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
