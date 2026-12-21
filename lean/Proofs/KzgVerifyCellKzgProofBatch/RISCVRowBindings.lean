import Proofs.KzgVerifyCellKzgProofBatch.RISCVRowCounter

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Rows

open Blocks (Context)
open Crypto.RISCV64 (CPU)

structure Bindings (l : Layout) (v : Input) (u s : CPU) (m : Nat) : Prop where
  sp : s.reg 2 = (stack u).body
  keys : s.reg 18 = (l.commitments.payload 48 v.commitments.size).base
  cells : s.reg 20 = (l.cells.payload 2048 v.cells.size).base
  proofs : s.reg 21 = (l.proofs.payload 48 v.proofs.size).base
  columns : ∀ i : Fin 11, s.mem.read64 ((stack u).body + BitVec.ofNat 64 (8 * i.val)) =
    (Columns.area l v i.val).base
  kept : s.mem.read64 ((stack u).body + 88#64) = BitVec.ofNat 64 m

variable {c : Context} {l : Layout} {v : Input} {u s : CPU} {r : Rows} {k m n : Nat}

theorem initial (h : Arrays.Initial c l v u s) (e : Entry l v u)
    (rights : Grants c .commitments .test s) :
    Bindings l v u s 0 ∧ Cursor c .commitments 0 v.commitments.size s := by
  refine ⟨⟨h.args.stack,h.args.keys,h.args.cells,h.args.proofs,h.columns,h.count⟩,
    h.pc,h.image,?_,?_,rights⟩
  · rw [h.index]
    rfl
  · rw [h.args.n,e.count]

theorem Bindings.guard (b : Bindings l v u s m) (h : Cursor c r k n s) :
    Bindings l v u (tested r s) m ∧ (tested r s).reg 25 = BitVec.ofNat 64 k := by
  obtain ⟨⟨sp,_,keys,_,cells,proofs,_,_,_⟩,mem,idx⟩ := h.frame
  refine ⟨⟨sp.trans b.sp,keys.trans b.keys,cells.trans b.cells,proofs.trans b.proofs,?_,?_⟩,?_⟩
  · rw [mem]
    exact b.columns
  · rw [mem]
    exact b.kept
  · rw [idx,← h.current,BitVec.ofNat_toNat]
    simp

theorem Bindings.addresses (b : Bindings l v u s m) (proof : Bool)
    (idx : s.reg 25 = BitVec.ofNat 64 k) :
    let p := PointRow.make l v proof k m
    input s (Validate.row p) = p.source.base ∧ output s (Validate.row p) = p.output.base := by
  dsimp only
  rw [← PointRow.source_base,← PointRow.output_base,PointRow.make_array]
  have key := b.columns 2
  have prf := b.columns 3
  cases proof
  · change s.reg 25 * 48#64 + s.reg 18 = _ ∧
      s.mem.read64 (s.reg 2 + 88#64) * 144#64 +
      s.mem.read64 (s.reg 2 + 16#64) = _
    rw [idx,b.keys,b.sp,b.kept]
    exact ⟨rfl,congrArg (fun a => BitVec.ofNat 64 m * 144#64 + a) key⟩
  · change s.reg 25 * 48#64 + s.reg 21 = _ ∧
      s.reg 25 * 144#64 + s.mem.read64 (s.reg 2 + 24#64) = _
    rw [idx,b.proofs,b.sp]
    exact ⟨rfl,congrArg (fun a => BitVec.ofNat 64 k * 144#64 + a) prf⟩

#print axioms initial
#print axioms Bindings.guard
#print axioms Bindings.addresses
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Rows
