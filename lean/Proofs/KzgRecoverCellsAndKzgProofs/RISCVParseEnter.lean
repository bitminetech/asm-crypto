import Proofs.KzgRecoverCellsAndKzgProofs.RISCVRowPair

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 4200000

namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Parse
open Crypto.BlsMillerLoop (Stack)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Crypto.HMACSHA256 (stackRegion)
open Entrance (stack)
open Entrance.Blocks (Context)
open Entrance.Rows
open CellRow (make)
open Crypto.RISCV64 (CPU)

structure Bindings (l : Layout) (v : Input) (u s : CPU) : Prop where
  sp : s.reg 2 = (stack u).body
  cells : s.reg 19 = (l.cells.payload 2048 v.cells.size).base
  work : s.reg 20 = l.work + 8

def child (c : Context) (s : CPU) := launched c s

structure Start (c : Context) (l : Layout) (v : Input) (u s : CPU) (k : Nat) : Prop where
  body : Body c s
  bindings : Bindings l v u s
  space : l.Space v (stack u)
  index : s.reg 24 = BitVec.ofNat 64 k

variable {c : Context} {l : Layout} {v : Input} {u s : CPU} {k : Nat}

theorem Start.addresses (h : Start c l v u s k) :
    input s = (make l v k).source.base ∧ Entrance.Rows.output s = (make l v k).poly.base := by
  rw [← CellRow.source_base,← CellRow.output_base,CellRow.make_array,input,Entrance.Rows.output,
    h.index,h.bindings.cells,h.bindings.work]
  exact ⟨rfl,rfl⟩

private theorem fields (c : CellRoutine.Call) (b : BitVec 64) (t : CPU) :
    let u := Calls.entered c b t
    u.pc = CellRoutine.target c b ∧ u.mem = t.mem ∧
    u.reg 1 = CellRoutine.link 4 c b ∧ u.reg 2 = t.reg 2 ∧
    u.reg 10 = t.reg 10 ∧ u.reg 11 = t.reg 11 ∧ u.reg 12 = t.reg 12 := by
  simp (config := {decide := true}) [Calls.entered,CPU.reg,CPU.put]

private theorem of_fields (h : Start c l v u s k) (a : CPU)
    (pc : a.pc = target c.base) (ra : a.reg 1 = c.base + 172#64)
    (inp : a.reg 10 = (make l v k).source.base) (cnt : a.reg 11 = c.base - 11128#64)
    (out : a.reg 12 = (make l v k).poly.base) (pos : a.reg 2#5 = (stack u).child) :
    Entry (make l v k) c.base a := by
  have depth : 336 ≤ (stack u).depth := by change _ ≤ 2592; decide
  have inside := Stack.child_in h.space.room depth
  refine ⟨pc,ra,inp,cnt,out,?_,?_,?_⟩
  · rw [pos]
    exact depth.trans (Stack.available h.space.room)
  · unfold Crypto.Kzg.BlobToPoly.RISCV64.stackArea
    rw [pos]
    exact fun p hit => h.space.scratch p ⟨inside p hit.1,hit.2⟩
  · unfold Crypto.Kzg.BlobToPoly.RISCV64.stackArea
    rw [pos]
    exact fun p hit => h.space.inputs .cells p
      ⟨inside p hit.1,h.space.valid.cells.inside p hit.2⟩

theorem Start.enter (h : Start c l v u s k) :
    Entry (make l v k) c.base (child c s) ∧ (child c s).reg 2 = (stack u).child ∧
    (child c s).mem = s.mem := by
  obtain ⟨inp,cnt,out,_,sp,mem,_,_,_⟩ := arguments s
  rw [h.addresses.1] at inp
  rw [h.addresses.2] at out
  rw [h.body.pc,BitVec.add_assoc] at cnt
  have cnt' : (prepared s).reg 11 = c.base - 11128#64 := by rw [BitVec.sub_eq_add_neg];exact cnt
  have dest : CellRoutine.target call c.base = target c.base := by
    change c.base + BitVec.ofInt 64 (-21536) = _
    unfold target
    bv_omega
  have ret : CellRoutine.link 4 call c.base = c.base + 172#64 := rfl
  obtain ⟨pc,same,ra,stk,x,y,z⟩ := fields call c.base (prepared s)
  have pos := stk.trans (sp.trans h.bindings.sp)
  have top : (stack u).body = (stack u).child := by simp [Stack.child,Entrance.stack]
  exact ⟨of_fields h _ (pc.trans dest) (ra.trans ret) (x.trans inp) (y.trans cnt')
    (z.trans out) (pos.trans top),pos.trans top,same.trans mem⟩

#print axioms Start.addresses
#print axioms Start.enter
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Parse
