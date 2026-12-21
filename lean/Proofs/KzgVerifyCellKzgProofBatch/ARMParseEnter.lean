import Proofs.KzgVerifyCellKzgProofBatch.ARMParseSite

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 4200000

namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Parse
open Crypto.BlsMillerLoop (Stack)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Crypto.HMACSHA256 (stackRegion)
open Entrance (stack)
open Entrance.Blocks (Context)
open Entrance.Rows
open CellRow (make)
open Arm64 (State)

def child (c : Context) (s : State) := launched c .cells s

structure Start (c : Context) (l : Layout) (v : Input) (u s : State) (k m : Nat) : Prop where
  body : Body c .cells s
  bindings : Bindings l v u s m
  space : l.Space v (stack u)
  index : s.readReg64 .x27 = BitVec.ofNat 64 k

variable {c : Context} {l : Layout} {v : Input} {u s : State} {k m : Nat}

theorem Start.addresses (h : Start c l v u s k m) :
    input s .cells = (make l v k).source.base ∧ output s .cells = (make l v k).poly.base := by
  have col := h.bindings.columns 4
  rw [← CellRow.source_base,← CellRow.output_base,CellRow.make_array,input,output,
    h.index,h.bindings.cells,h.bindings.sp]
  exact ⟨rfl,congrArg (fun a => a + (BitVec.ofNat 64 k <<< 11)) col⟩

theorem Start.enter (h : Start c l v u s k m) :
    Entry (make l v k) c.base (child c s) ∧ (child c s).sp = (stack u).child ∧
    (child c s).mem = s.mem := by
  obtain ⟨inp,cnt,out,_,sp,mem,live,_,_⟩ := arguments .cells s h.body.reads
  specialize out rfl
  rw [h.addresses.1] at inp
  rw [h.addresses.2] at out
  rw [if_pos rfl,h.body.pc,BitVec.add_assoc] at cnt
  have dest : CellRoutine.target (call .cells) c.base = target c.base := by
    change c.base + BitVec.ofInt 64 (-9744) = _
    unfold target
    bv_omega
  have ret : CellRoutine.link 4 (call .cells) c.base = c.base + 540#64 := rfl
  have depth : 224 ≤ (stack u).depth := by change _ ≤ 3856; decide
  have inside := Stack.child_in h.space.room depth
  have pos : (child c s).sp = (stack u).child := by
    exact sp.trans (by simpa [Stack.child,Entrance.stack] using h.bindings.sp)
  refine ⟨⟨dest,ret,inp,cnt,out,?_,?_,?_,live.trans h.body.live⟩,pos,mem⟩
  · rw [pos]
    exact depth.trans (Stack.available h.space.room)
  · unfold Crypto.Kzg.BlobToPoly.ARM64.frameArea
    rw [pos]
    exact fun p hit => h.space.scratch p ⟨inside p hit.1,hit.2⟩
  · unfold Crypto.Kzg.BlobToPoly.ARM64.frameArea
    rw [pos]
    exact fun p hit => h.space.inputs .cells p
      ⟨inside p hit.1,h.space.valid.cells.inside p hit.2⟩

#print axioms Start.addresses
#print axioms Start.enter
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Parse
