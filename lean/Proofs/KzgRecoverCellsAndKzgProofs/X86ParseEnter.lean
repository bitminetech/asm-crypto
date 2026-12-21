import Proofs.KzgRecoverCellsAndKzgProofs.X86RowPair

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 4200000

namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Parse
open Crypto.BlsMillerLoop (Stack)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Crypto.HMACSHA256 (stackRegion)
open Entrance (stack)
open Entrance.Blocks (Context)
open Entrance.Rows
open CellRow (make)
open X86
open Crypto.X86_64 (byteView byteView_read64)

structure Bindings (l : Layout) (v : Input) (u s : Cpu) : Prop where
  sp : s.regs.get .rsp = (stack u).body
  cells : s.regs.get .r12 = (l.cells.payload 2048 v.cells.size).base
  work : s.regs.get .r13 = l.work + 8

def child (c : Context) (s : Cpu) := launched c s

structure Start (c : Context) (l : Layout) (v : Input) (u s : Cpu) (k : Nat) : Prop where
  body : Body c s
  bindings : Bindings l v u s
  space : l.Space v (stack u)
  index : s.regs.get .rax = BitVec.ofNat 64 k

variable {c : Context} {l : Layout} {v : Input} {u s : Cpu} {k : Nat}

theorem Start.addresses (h : Start c l v u s k) :
    input s = (make l v k).source.base ∧ Entrance.Rows.output s = (make l v k).poly.base := by
  rw [← CellRow.source_base,← CellRow.output_base,CellRow.make_array,input,Entrance.Rows.output,
    h.index,h.bindings.cells,h.bindings.work]
  exact ⟨rfl,rfl⟩

theorem Start.enter (h : Start c l v u s k) :
    Entry (make l v k) c.base (child c s) ∧ (child c s).regs.get .rsp = (stack u).child ∧
    (child c s).mem = s.mem.writeSize .q (stack u).child (c.base + 218#64) := by
  obtain ⟨inp,cnt,out,_,sp,mem,live,_⟩ := arguments s h.body.live
  rw [h.addresses.1] at inp
  rw [h.addresses.2] at out
  rw [h.body.pc,BitVec.add_assoc] at cnt
  have dest : CellRoutine.target call c.base = target c.base := by
    change c.base + BitVec.ofInt 64 (-14784) = _
    unfold target
    bv_omega
  have ret : CellRoutine.link 5 call c.base = c.base + 218#64 := rfl
  have depth : 200 ≤ (stack u).depth := by change _ ≤ 2352; decide
  have inside := Stack.child_in h.space.room depth
  have pos : (child c s).regs.get .rsp = (stack u).child := by
    change (prepared s).regs.get .rsp - 8#64 = _
    rw [h.body.stack,h.bindings.sp]
    rfl
  refine ⟨⟨dest,?_,inp,cnt,out,?_,?_,?_,live⟩,pos,?_⟩
  · rw [pos]
    change ((prepared s).mem.writeSize .q ((prepared s).regs.get .rsp - 8#64) _).readSize .q _ = _
    rw [h.body.stack,h.bindings.sp,ret]
    exact Crypto.X86_64.read64_write64 _ _ _
  · rw [pos]
    exact depth.trans (Stack.available h.space.room)
  · unfold Crypto.Kzg.BlobToPoly.X86_64.stackArea
    rw [pos]
    exact fun p hit => h.space.scratch p ⟨inside p hit.1,hit.2⟩
  · unfold Crypto.Kzg.BlobToPoly.X86_64.stackArea
    rw [pos]
    exact fun p hit => h.space.inputs .cells p
      ⟨inside p hit.1,h.space.valid.cells.inside p hit.2⟩
  · change (prepared s).mem.writeSize .q ((prepared s).regs.get .rsp - 8#64) _ = _
    change (prepared s).mem = s.mem at mem
    rw [h.body.stack,h.bindings.sp,ret,mem]
    rfl

#print axioms Start.addresses
#print axioms Start.enter
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Parse
