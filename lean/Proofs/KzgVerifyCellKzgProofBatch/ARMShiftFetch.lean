import Proofs.KzgVerifyCellKzgProofBatch.ARMShiftCursor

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

structure Fetch (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (u : State) (i : Nat) (s : State) : Prop extends Cursor c l v p y u i s where
  lt : i < v.commitments.size
  readPtr : (tested s).mem.canRead (slot (tested s)) 8 = true

def located (s : State) := found (tested s)

theorem Fetch.addr (h : Fetch c l v p y u i s) :
    slot (tested s) = Shifts.indices l v + BitVec.ofNat 64 (8 * i) := by
  obtain ⟨keep,_,_,idx⟩ := h.toCursor.effect
  have number : s.readReg64 .x27 = BitVec.ofNat 64 i := by rw [← h.idx]; simp
  rw [slot,keep.2.2.2.1,h.pointer,idx,number,BitVec.ofNat_mul]
  bv_omega

def Fetch.index (h : Fetch c l v p y u i s) :=
  indexValue (v.indices[i]'(h.lt.trans_eq h.bank.room.ready.indices.symm))

theorem Fetch.bound (h : Fetch c l v p y u i s) : h.index < 128 :=
  Shifts.indexBound h.bank.room.ready _

theorem Fetch.effect (h : Fetch c l v p y u i s) :
    let t := located s
    t.pc = c.base + 1052#64 ∧ Arrays.Keep s t ∧ t.mem = s.mem ∧
    t.readReg64 .x27 = BitVec.ofNat 64 i ∧
    t.readReg64 .x9 = BitVec.ofNat 64 h.index := by
  obtain ⟨keep,mem,pc,idx⟩ := h.toCursor.effect
  obtain ⟨after,k,m,j,place⟩ := lookup_effect (tested s) h.readPtr
  refine ⟨?_,keep.trans k,m.trans mem,?_,?_⟩
  · rw [located,after,pc,if_pos h.lt,BitVec.add_assoc];rfl
  · rw [located,j,idx,← h.idx]; simp
  · rw [located,place,h.addr,mem]
    exact Shifts.readIndex h.progress.indices (h.lt.trans_eq h.bank.room.ready.indices.symm)

theorem Fetch.path (h : Fetch c l v p y u i s) :
    Path c (tested s) (decodedEvents (code .lookup) (tested s)) (located s) := by
  obtain ⟨keep,mem,pc,_⟩ := h.toCursor.effect
  rw [if_pos h.lt] at pc
  exact replay (c := c) .lookup (tested s) pc (Blocks.sameImage h.image mem)
    (h.effect.2.1.2.2.2.2.2.2.2.2.2.trans h.live)

theorem Fetch.paired (h : Fetch c l v p y u i s) (g : Fetch c l v p y w i t)
    (same : stack u = stack w) :
    ∃ log, Path c s log (located s) ∧ Path c t log (located t) ∧ log.length = 3 := by
  obtain ⟨log,left,right,n⟩ := h.toCursor.pair g.toCursor same
  have pc := (h.toCursor.effect).2.2.1.trans (g.toCursor.effect).2.2.1.symm
  have sp := (h.toCursor.effect).1.1.trans
    (h.bank.sp.trans ((congrArg Crypto.BlsMillerLoop.Stack.body same).trans
      (g.bank.sp.symm.trans (g.toCursor.effect).1.1.symm)))
  have eq : decodedEvents (code .lookup) (tested s) = decodedEvents (code .lookup) (tested t) := by
    rw [lookup_trace (tested s) h.readPtr,lookup_trace (tested t) g.readPtr,
      pc,sp,h.addr,g.addr,show (found (tested s)).pc = (found (tested t)).pc from h.effect.1.trans g.effect.1.symm]
  refine ⟨_,left.append h.path,right.append (eq.symm ▸ g.path),?_⟩
  rw [List.length_append,n];rfl

#print axioms Fetch.bound
#print axioms Fetch.addr
#print axioms Fetch.effect
#print axioms Fetch.path
#print axioms Fetch.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Shift
