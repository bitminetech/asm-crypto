import Proofs.KzgVerifyBlobKzgProofBatch.RISCVReachedTables

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation
open Crypto.Baseline (Region Address Authority)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU)
open Loops (Guard test back testState backState Back)
open Calculate (RowTrace Body)
open Reject (Gate Exit next out)

open Initialize (frame first Launch Setup)
attribute [local irreducible] first
variable {ctx : Context} {v : Input} {w : Buffers} {i : Nat} {s u t : CPU}
    {row : RowTrace} {check : Check} {a : Batch} {trace : Trace} {k : Option Check}
variable {l : Caller.Layout} {entry : CPU} {env : Records.Context}

open Initialize (Columns Positions)
open Crypto.BlsMillerLoop (Unchanged)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)

variable {parent : Crypto.Baseline.BorrowScope}

structure Active (ctx : Context) (l : Caller.Layout) (v : Input) (entry : CPU) (i : Nat) (s : CPU) : Prop
    extends Source ctx l v entry i s where
  tables : Tables l v s
  index : s.reg 24 = BitVec.ofNat 64 i

theorem Reached.active (past : Reached ctx v (l.buffers v) (Initialize.first entry) i s)
    (h : Setup (Initial.records ctx parent) l v entry)
    (start : Launch (Initial.records ctx parent) l v entry)
    (columns : Columns l v (Initialize.first entry)) (ptr : ctx.stack = (frame entry).child)
    (lt : i < v.blobs.size) : Active ctx l v entry i (testState s) := by
  have guard := past.guard start.guard
  refine ⟨past.source h start ptr guard lt,
    (past.tables h start columns ptr).test (ctx := ctx) guard,?_⟩
  have idx := guard.state.2.2.2.2
  rw [← guard.row,BitVec.ofNat_toNat]
  exact idx

theorem Active.body (d : Active ctx l v entry i s) : s.reg 2 = (frame entry).body := by
  have ptr := d.stack
  simpa [Crypto.BlsMillerLoop.Stack.child,frame] using ptr

theorem Active.advance (d : Active ctx l v entry i s) (regs : Preserves s t)
    (same : t.reg 2 = s.reg 2)
    (held : Caller.Effect l v (frame entry) s.mem t.mem) :
    Active ctx l v entry i t := by
  refine ⟨⟨d.valid,d.lt,d.space,d.ptr,?_,held.inputs d.space d.inputs⟩,
    d.tables.effect regs d.space d.body same held,?_⟩
  · rw [same]
    exact d.stack
  · exact regs.index.trans d.index

theorem Active.gate (d : Active ctx l v entry i s) (which : Check) :
    Active ctx l v entry i (next which ctx.base s) := by
  apply d.advance (Preserves.next _ _ _) (gateStack _ _ _)
  cases which <;> exact Caller.Effect.refl _ _ _ _

theorem Active.calc (d : Active ctx l v entry i s) : Calculate.Frame ((l.buffers v).layout v i) s :=
  ⟨d.index,d.tables.positions.blobs,d.tables.positions.keys,d.tables.positions.scratch,
    d.tables.columns.zs,d.tables.columns.ys⟩

#print axioms Reached.active
#print axioms Active.body
#print axioms Active.advance
#print axioms Active.gate
#print axioms Active.calc
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation
