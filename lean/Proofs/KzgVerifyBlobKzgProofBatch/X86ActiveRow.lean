import Proofs.KzgVerifyBlobKzgProofBatch.X86ReachedTables

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validation
open Crypto.Baseline (Region Address Authority)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86
open Loops (Guard test back testState backState Back)
open Calculate (RowTrace Body)
open Reject (Gate Exit next out)

open Initialize (frame first Launch Setup)
attribute [local irreducible] first
variable {ctx : Context} {v : Input} {w : Buffers} {i : Nat} {s u t : Cpu}
    {row : RowTrace} {check : Check} {a : Batch} {trace : Trace} {k : Option Check}
variable {l : Caller.Layout} {entry : Cpu} {env : Records.Context}

open Initialize (Columns Positions)
open Crypto.BlsMillerLoop (Unchanged)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)

variable {parent : Crypto.Baseline.BorrowScope}

structure Active (ctx : Context) (l : Caller.Layout) (v : Input) (entry : Cpu) (i : Nat) (s : Cpu) : Prop
    extends Source ctx l v entry i s where
  tables : Tables l v s
  index : Loops.index s = BitVec.ofNat 64 i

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

theorem Active.body (d : Active ctx l v entry i s) : s.regs.get .rsp = (frame entry).body := by
  have ptr := d.stack
  change s.regs.get .rsp - 8#64 = (frame entry).body - 8#64 at ptr
  bv_omega

theorem Active.advance (d : Active ctx l v entry i s) (regs : Preserves s t)
    (same : t.regs.get .rsp = s.regs.get .rsp)
    (held : Caller.Effect l v (frame entry) (Crypto.X86_64.byteView s.mem) (Crypto.X86_64.byteView t.mem)) :
    Active ctx l v entry i t := by
  refine ⟨⟨d.valid,d.lt,d.space,d.ptr,?_,held.inputs d.space d.inputs⟩,
    d.tables.effect regs d.space d.body same held,?_⟩
  · rw [same]
    exact d.stack
  · have keep := held.locals d.space
    have whole := Crypto.HMACSHA256.stackRegion_valid (frame entry).sp (frame entry).own
      (by have := d.space.room; unfold Crypto.BlsMillerLoop.Stack.fits Crypto.BlsMillerLoop.Stack.size at this; omega)
    have ok : 80 + 8 ≤ (frame entry).own := by exact (by decide : 80 + 8 ≤ 152)
    refine Eq.trans ?_ d.index
    unfold Loops.index Loops.addr
    rw [same,d.body,byteView_read64,byteView_read64]
    exact BlsPairingCheck.keep_word (keep.sub (regionSlice_inside _ 80 8 whole ok))
      (regionSlice_valid _ 80 8 whole ok)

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
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validation
