import Proofs.KzgVerifyBlobKzgProofBatch.RISCVTurnRegisters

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

structure Tables (l : Caller.Layout) (v : Input) (s : CPU) : Prop where
  positions : Positions l v s
  columns : Columns l v s

theorem Tables.keep (d : Tables l v s) (regs : Preserves s t)
    (words : ∀ off : Nat, off + 8 ≤ 40 →
      t.mem.read64 (t.reg 2 + BitVec.ofNat 64 off) =
        s.mem.read64 (s.reg 2 + BitVec.ofNat 64 off)) :
    Tables l v t :=
  ⟨⟨regs.cfg.trans d.positions.cfg,
    regs.blobs.trans d.positions.blobs,
    regs.keys.trans d.positions.keys,
    regs.proofs.trans d.positions.proofs,
    regs.scratch.trans d.positions.scratch,
    regs.out.trans d.positions.out,
    regs.count.trans d.positions.count,
    regs.cg.trans d.positions.cg,
    regs.pg.trans d.positions.pg⟩,
    ⟨regs.zs.trans d.columns.zs,
    regs.ys.trans d.columns.ys,
    (words 0 (by decide)).trans d.columns.powers,
    (words 8 (by decide)).trans d.columns.products,
    (words 16 (by decide)).trans d.columns.differences,
    (words 24 (by decide)).trans d.columns.message,
    (words 32 (by decide)).trans d.columns.msm⟩⟩

theorem Tables.effect (d : Tables l v s) (regs : Preserves s t)
    (space : Caller.Space l v (frame entry))
    (stack : s.reg 2 = (frame entry).body) (same : t.reg 2 = s.reg 2)
    (held : Caller.Effect l v (frame entry) s.mem t.mem) :
    Tables l v t := by
  have frameOk := Crypto.HMACSHA256.stackRegion_valid (frame entry).sp (frame entry).own
    (by have := space.room; unfold Crypto.BlsMillerLoop.Stack.fits Crypto.BlsMillerLoop.Stack.size at this; omega)
  apply d.keep regs
  intro off fits
  have sub : off + 8 ≤ (frame entry).own := by
    change off + 8 ≤ 160
    omega
  rw [same,stack]
  exact BlsPairingCheck.keep_word
    ((held.locals space).sub (regionSlice_inside _ off 8 frameOk sub))
    (regionSlice_valid _ off 8 frameOk sub)

theorem Tables.jump (d : Tables l v s)
    (_jump : Back .validate ctx.profile ctx.base i v.blobs.size s) :
    Tables l v (backState s) := by
  rw [backState,Loops.advance]
  obtain ⟨⟨cfg,blobs,keys,proofs,scratch,out,count,cg,pg⟩,⟨zs,ys,rp,zr,cm,data,msm⟩⟩ := d
  constructor <;> constructor <;>
    simp (config := {decide := true}) [Loops.advanced,CPU.reg,CPU.put] at * <;> assumption

#print axioms Tables.keep
#print axioms Tables.effect
#print axioms Tables.jump
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation
