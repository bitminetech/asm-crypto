import Proofs.KzgVerifyCellKzgProofBatch.X86ParseSite

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 4200000

namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Parse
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

def child (c : Context) (s : Cpu) := launched c .cells s

structure Start (c : Context) (l : Layout) (v : Input) (u s : Cpu) (k m : Nat) : Prop where
  body : Body c .cells s
  bindings : Bindings l v u s m
  space : l.Space v (stack u)
  index : s.regs.get .rax = BitVec.ofNat 64 k

variable {c : Context} {l : Layout} {v : Input} {u s : Cpu} {k m : Nat}

theorem Start.addresses (h : Start c l v u s k m) :
    input s .cells = (make l v k).source.base ∧ output s .cells = (make l v k).poly.base := by
  have col := h.bindings.columns 4
  rw [← CellRow.source_base,← CellRow.output_base,CellRow.make_array,input,output,
    h.index,h.bindings.cells,h.bindings.sp,byteView_read64]
  exact ⟨rfl,congrArg (fun a => a + (BitVec.ofNat 64 k <<< 11)) col⟩

theorem Start.enter (h : Start c l v u s k m) :
    Entry (make l v k) c.base (child c s) ∧ (child c s).regs.get .rsp = (stack u).child ∧
    (child c s).mem = s.mem.writeSize .q (stack u).child (c.base + 615#64) := by
  obtain ⟨inp,cnt,out,_,sp,mem,live⟩ := arguments .cells s h.body.live
  specialize out rfl
  rw [h.addresses.1] at inp
  rw [h.addresses.2] at out
  rw [if_pos rfl,h.body.pc,BitVec.add_assoc] at cnt
  have dest : CellRoutine.target (call .cells) c.base = target c.base := by
    change c.base + BitVec.ofInt 64 (-12336) = _
    unfold target
    bv_omega
  have ret : CellRoutine.link 5 (call .cells) c.base = c.base + 615#64 := rfl
  have depth : 200 ≤ (stack u).depth := by change _ ≤ 3688; decide
  have inside := Stack.child_in h.space.room depth
  have pos : (child c s).regs.get .rsp = (stack u).child := by
    change (prepared .cells s).regs.get .rsp - 8#64 = _
    rw [h.body.stack,h.bindings.sp]
    rfl
  refine ⟨⟨dest,?_,inp,cnt,out,?_,?_,?_,live⟩,pos,?_⟩
  · rw [pos]
    change ((prepared .cells s).mem.writeSize .q ((prepared .cells s).regs.get .rsp - 8#64) _).readSize .q _ = _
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
  · change (prepared .cells s).mem.writeSize .q ((prepared .cells s).regs.get .rsp - 8#64) _ = _
    change (prepared .cells s).mem = s.mem at mem
    rw [h.body.stack,h.bindings.sp,ret,mem]
    rfl

#print axioms Start.addresses
#print axioms Start.enter
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Parse
