import Proofs.KzgVerifyCellKzgProofBatch.X86RowCounter

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Rows

open Blocks (Context)
open X86
open Crypto.X86_64 (byteView byteView_read64)

structure Bindings (l : Layout) (v : Input) (u s : Cpu) (m : Nat) : Prop where
  sp : s.regs.get .rsp = (stack u).body
  keys : s.regs.get .rbp = (l.commitments.payload 48 v.commitments.size).base
  cells : s.regs.get .r13 = (l.cells.payload 2048 v.cells.size).base
  proofs : s.regs.get .r14 = (l.proofs.payload 48 v.proofs.size).base
  columns : ∀ i : Fin 11, (byteView s.mem).read64 ((stack u).body + BitVec.ofNat 64 (8 * i.val)) =
    (Columns.area l v i.val).base
  kept : (byteView s.mem).read64 ((stack u).body + 88#64) = BitVec.ofNat 64 m

variable {c : Context} {l : Layout} {v : Input} {u s : Cpu} {r : Rows} {k m n : Nat}

theorem initial (h : Arrays.Initial c l v u s) (e : Entry l v u)
    (target : canonical (c.base + 565#64) = true)
    (rights : Grants c .commitments .test s) :
    Bindings l v u s 0 ∧ Cursor c .commitments 0 v.commitments.size s := by
  refine ⟨⟨h.args.stack,h.args.keys,h.args.cells,h.args.proofs,h.columns,h.count⟩,
    h.pc,h.image,?_,?_,h.args.live,?_,rights⟩
  · rw [index,addr,h.args.stack]
    exact congrArg BitVec.toNat h.index
  · rw [count,h.args.stack]
    exact (congrArg BitVec.toNat h.args.n).trans e.count
  · rw [h.pc,BitVec.add_assoc]
    exact target

theorem Bindings.guard (b : Bindings l v u s m) (h : Cursor c r k n s) :
    Bindings l v u (tested r s) m ∧ (tested r s).regs.get .rax = BitVec.ofNat 64 k := by
  obtain ⟨⟨sp,_,keys,_,cells,proofs,_,_⟩,mem,idx⟩ := h.frame
  refine ⟨⟨sp.trans b.sp,keys.trans b.keys,cells.trans b.cells,proofs.trans b.proofs,?_,?_⟩,?_⟩
  · rw [mem]
    exact b.columns
  · rw [mem]
    exact b.kept
  · rw [idx,← h.current,BitVec.ofNat_toNat]
    simp

theorem Bindings.addresses (b : Bindings l v u s m) (proof : Bool)
    (idx : s.regs.get .rax = BitVec.ofNat 64 k) :
    let p := PointRow.make l v proof k m
    input s (Validate.row p) = p.source.base ∧ output s (Validate.row p) = p.output.base := by
  dsimp only
  rw [← PointRow.source_base,← PointRow.output_base,PointRow.make_array]
  have key := b.columns 2
  have prf := b.columns 3
  cases proof
  · change s.regs.get .rax * 48#64 + s.regs.get .rbp = _ ∧
      s.mem.readSize .q (s.regs.get .rsp + 88#64) * 144#64 +
      s.mem.readSize .q (s.regs.get .rsp + 16#64) = _
    rw [idx,b.keys,b.sp,byteView_read64,byteView_read64,b.kept]
    exact ⟨rfl,congrArg (fun a => BitVec.ofNat 64 m * 144#64 + a) key⟩
  · change s.regs.get .rax * 48#64 + s.regs.get .r14 = _ ∧
      s.regs.get .rax * 144#64 + s.mem.readSize .q (s.regs.get .rsp + 24#64) = _
    rw [idx,b.proofs,b.sp,byteView_read64]
    exact ⟨rfl,congrArg (fun a => BitVec.ofNat 64 k * 144#64 + a) prf⟩

#print axioms initial
#print axioms Bindings.guard
#print axioms Bindings.addresses
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Rows
