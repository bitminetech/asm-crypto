import Proofs.KzgVerifyBlobKzgProofBatch.ARMTurnRegisters

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation
open Crypto.Baseline (Region Address Authority)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 (State)
open Loops (Guard test back testState backState Back)
open Calculate (RowTrace Body)
open Reject (Gate Exit next out)

open Initialize (frame first Launch Setup)
attribute [local irreducible] first
variable {ctx : Context} {v : Input} {w : Buffers} {i : Nat} {s u t : State}
    {row : RowTrace} {check : Check} {a : Batch} {trace : Trace} {k : Option Check}
variable {l : Caller.Layout} {entry : State} {env : Records.Context}

open Initialize (Columns Positions)
open Crypto.BlsMillerLoop (Unchanged)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)

structure Tables (l : Caller.Layout) (v : Input) (s : State) : Prop where
  positions : Positions l v s
  columns : Columns l v s

theorem Tables.keep (d : Tables l v s) (regs : Preserves s t)
    (words : ∀ off : Nat, off + 8 ≤ 72 →
      t.mem.read64 (t.sp + BitVec.ofNat 64 off) =
        s.mem.read64 (s.sp + BitVec.ofNat 64 off)) :
    Tables l v t :=
  ⟨⟨regs.cfg.trans d.positions.cfg,
    regs.blobs.trans d.positions.blobs,
    regs.keys.trans d.positions.keys,
    regs.proofs.trans d.positions.proofs,
    regs.scratch.trans d.positions.scratch,
    regs.out.trans d.positions.out,
    regs.count.trans d.positions.count,
    (words 0 (by decide)).trans d.positions.cg,
    (words 8 (by decide)).trans d.positions.pg⟩,
    ⟨(words 16 (by decide)).trans d.columns.zs,
    (words 24 (by decide)).trans d.columns.ys,
    (words 32 (by decide)).trans d.columns.powers,
    (words 40 (by decide)).trans d.columns.products,
    (words 48 (by decide)).trans d.columns.differences,
    (words 56 (by decide)).trans d.columns.message,
    (words 64 (by decide)).trans d.columns.msm⟩⟩

theorem Tables.effect (d : Tables l v s) (regs : Preserves s t)
    (space : Caller.Space l v (frame entry))
    (stack : s.sp = (frame entry).body) (same : t.sp = s.sp)
    (held : Caller.Effect l v (frame entry) s.mem t.mem) :
    Tables l v t := by
  have frameOk := Crypto.HMACSHA256.stackRegion_valid (frame entry).sp (frame entry).own
    (by have := space.room; unfold Crypto.BlsMillerLoop.Stack.fits Crypto.BlsMillerLoop.Stack.size at this; omega)
  apply d.keep regs
  intro off fits
  have sub : off + 8 ≤ (frame entry).own := by
    change off + 8 ≤ 176
    omega
  rw [same,stack]
  exact BlsPairingCheck.keep_word
    ((held.locals space).sub (regionSlice_inside _ off 8 frameOk sub))
    (regionSlice_valid _ off 8 frameOk sub)

theorem Tables.jump (d : Tables l v s)
    (_jump : Back .validate ctx.profile ctx.base i v.blobs.size s) :
    Tables l v (backState s) := by
  rw [backState,Loops.advance]
  exact ⟨⟨d.positions.cfg,
    d.positions.blobs,
    d.positions.keys,
    d.positions.proofs,
    d.positions.scratch,
    d.positions.out,
    d.positions.count,
    d.positions.cg,
    d.positions.pg⟩,
    ⟨d.columns.zs,
    d.columns.ys,
    d.columns.powers,
    d.columns.products,
    d.columns.differences,
    d.columns.message,
    d.columns.msm⟩⟩

#print axioms Tables.keep
#print axioms Tables.effect
#print axioms Tables.jump
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation
