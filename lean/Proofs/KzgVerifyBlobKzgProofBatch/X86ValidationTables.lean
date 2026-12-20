import Proofs.KzgVerifyBlobKzgProofBatch.X86TurnRegisters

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

structure Tables (l : Caller.Layout) (v : Input) (s : Cpu) : Prop where
  positions : Positions l v s
  columns : Columns l v s

theorem Tables.keep (d : Tables l v s) (regs : Preserves s t)
    (words : ∀ off : Nat, off + 8 ≤ 80 →
      t.mem.readSize .q (t.regs.get .rsp + BitVec.ofNat 64 off) =
        s.mem.readSize .q (s.regs.get .rsp + BitVec.ofNat 64 off)) :
    Tables l v t :=
  ⟨⟨regs.cfg.trans d.positions.cfg,
    regs.blobs.trans d.positions.blobs,
    regs.keys.trans d.positions.keys,
    (words 72 (by decide)).trans d.positions.proofs,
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
    (stack : s.regs.get .rsp = (frame entry).body) (same : t.regs.get .rsp = s.regs.get .rsp)
    (held : Caller.Effect l v (frame entry) (Crypto.X86_64.byteView s.mem) (Crypto.X86_64.byteView t.mem)) :
    Tables l v t := by
  have frameOk := Crypto.HMACSHA256.stackRegion_valid (frame entry).sp (frame entry).own
    (by have := space.room; unfold Crypto.BlsMillerLoop.Stack.fits Crypto.BlsMillerLoop.Stack.size at this; omega)
  apply d.keep regs
  intro off fits
  have sub : off + 8 ≤ (frame entry).own := by
    change off + 8 ≤ 152
    omega
  rw [same,stack,byteView_read64,byteView_read64]
  exact BlsPairingCheck.keep_word
    ((held.locals space).sub (regionSlice_inside _ off 8 frameOk sub))
    (regionSlice_valid _ off 8 frameOk sub)

theorem Tables.jump (d : Tables l v s)
    (jump : Back .validate ctx.profile ctx.base i v.blobs.size ctx.adx ctx.auth s) :
    Tables l v (backState s) := by
  rw [backState,Loops.advance _ _ jump.live jump.canonicalPC,Loops.increased _ jump.live]
  apply d.keep (by constructor <;> rfl)
  intro off fits
  change (s.mem.writeSize .q (Loops.addr s) (Loops.index s + 1)).readSize .q
    (s.regs.get .rsp + BitVec.ofNat 64 off) = _
  rw [byteView_read64,byteView_write64,byteView_read64]
  apply StackSlots.other
  intro j
  have lt := j.isLt
  change 8 ≤ (BitVec.ofNat 64 off + BitVec.ofNat 64 j.val - 80#64).toNat
  simp only [BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

#print axioms Tables.keep
#print axioms Tables.effect
#print axioms Tables.jump
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validation
