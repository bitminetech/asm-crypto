import Proofs.KzgRecoverCellsAndKzgProofs.ARMRowPair

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 4200000

namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Parse
open Crypto.BlsMillerLoop (Stack)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Crypto.HMACSHA256 (stackRegion)
open Entrance (stack)
open Entrance.Blocks (Context)
open Entrance.Rows
open CellRow (make)
open Arm64 (State)

structure Bindings (l : Layout) (v : Input) (u s : State) : Prop where
  sp : s.sp = (stack u).body
  cells : s.readReg64 .x21 = (l.cells.payload 2048 v.cells.size).base
  work : s.readReg64 .x22 = l.work + 8

def child (c : Context) (s : State) := launched c s

structure Start (c : Context) (l : Layout) (v : Input) (u s : State) (k : Nat) : Prop where
  body : Body c s
  bindings : Bindings l v u s
  space : l.Space v (stack u)
  index : s.readReg64 .x26 = BitVec.ofNat 64 k

variable {c : Context} {l : Layout} {v : Input} {u s : State} {k : Nat}

theorem Start.addresses (h : Start c l v u s k) :
    input s = (make l v k).source.base ∧ Entrance.Rows.output s = (make l v k).poly.base := by
  rw [← CellRow.source_base,← CellRow.output_base,CellRow.make_array,input,Entrance.Rows.output,
    h.index,h.bindings.cells,h.bindings.work]
  exact ⟨rfl,rfl⟩

theorem Start.enter (h : Start c l v u s k) :
    Entry (make l v k) c.base (child c s) ∧ (child c s).sp = (stack u).child ∧
    (child c s).mem = s.mem := by
  obtain ⟨inp,cnt,out,_,sp,mem,live,_,_,_⟩ := arguments s
  rw [h.addresses.1] at inp
  rw [h.addresses.2] at out
  rw [h.body.pc,BitVec.add_assoc] at cnt
  have dest : CellRoutine.target call c.base = target c.base := by
    change c.base + BitVec.ofInt 64 (-12000) = _
    unfold target
    bv_omega
  have ret : CellRoutine.link 4 call c.base = c.base + 208#64 := rfl
  have depth : 224 ≤ (stack u).depth := by change _ ≤ 2464; decide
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
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Parse
