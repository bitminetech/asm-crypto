import Proofs.KzgVerifyCellKzgProofBatch.ARMShiftFetch

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Shift
open Blocks (Context Installed Path)
open Arm64 Crypto.ARM64.Imported

open Table (Prefix)
open Crypto.Reference.KzgCellIndices (indexValue)

open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {c : Context} {l : Layout} {v : Input} {u w s t : State} {y : Values} {p : Prefix} {i : Nat}

structure Visit (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (u : State) (i : Nat) (s : State) : Prop where
  fetch : Fetch c l v p y u i s
  read : Read (located s)

attribute [local irreducible] args located

theorem Visit.pointers (h : Visit c l v p y u i s) :
    dest (located s) = (Shifts.cell l v i).base ∧
    source (located s) = (Shifts.slot (l.work + 8) h.fetch.index).base := by
  obtain ⟨_,keep,mem,idx,pos⟩ := h.fetch.effect
  have table : s.mem.read64 ((stack u).body + 56#64) = (Shifts.area l v).base :=
    h.fetch.bank.columns 7
  rw [dest,source,keep.1,h.fetch.bank.sp,mem,table,idx,pos,
    keep.2.2.2.2.2.2.1,h.fetch.bank.work]
  exact ⟨Shifts.base _ _ _,Shifts.address _ _⟩

theorem Visit.ready (h : Visit c l v p y u i s) :
    let t := args (located s)
    Arrays.Keep s t ∧ t.mem = s.mem ∧ t.pc = c.base + 1072#64 ∧
    t.readReg64 .x12 = (Shifts.cell l v i).base ∧
    t.readReg64 .x11 = (Shifts.slot (l.work + 8) h.fetch.index).base ∧
    t.readReg64 .x27 = BitVec.ofNat 64 i := by
  obtain ⟨pc,keep,mem,idx,_⟩ := h.fetch.effect
  obtain ⟨k,m,after,d,r,j⟩ := args_effect (located s) h.read
  refine ⟨keep.trans k,m.trans mem,?_,d.trans h.pointers.1,r.trans h.pointers.2,j.trans idx⟩
  rw [after,pc,BitVec.add_assoc]; rfl

theorem Visit.path (h : Visit c l v p y u i s) :
    Path c (located s) (decodedEvents (code .args) (located s)) (args (located s)) := by
  have placed := Blocks.sameImage h.fetch.image h.fetch.effect.2.2.1
  have live := h.ready.1.2.2.2.2.2.2.2.2.2.trans h.fetch.live
  unfold args at live ⊢
  exact replay (c := c) .args _ h.fetch.effect.1 placed live

theorem Visit.paired (h : Visit c l v p y u i s) (g : Visit c l v p y w i t)
    (same : stack u = stack w) :
    ∃ log, Path c s log (args (located s)) ∧ Path c t log (args (located t)) ∧ log.length = 8 := by
  obtain ⟨log,left,right,n⟩ := h.fetch.paired g.fetch same
  have sp := h.fetch.bank.sp.trans ((congrArg Crypto.BlsMillerLoop.Stack.body same).trans g.fetch.bank.sp.symm)
  have addr := h.fetch.effect.2.1.1.trans (sp.trans g.fetch.effect.2.1.1.symm)
  have eq := args_trace _ _ h.read g.read
    (h.fetch.effect.1.trans g.fetch.effect.1.symm) addr
  refine ⟨_,left.append h.path,right.append (eq.symm ▸ g.path),?_⟩
  rw [List.length_append,n]; rfl

#print axioms Visit.pointers
#print axioms Visit.ready
#print axioms Visit.path
#print axioms Visit.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Shift
