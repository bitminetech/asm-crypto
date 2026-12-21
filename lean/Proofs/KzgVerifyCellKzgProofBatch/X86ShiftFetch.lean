import Proofs.KzgVerifyCellKzgProofBatch.X86ShiftCursor

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Shift
open Blocks (Context Installed)
open X86
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.ChaCha20.X86_64 (execute)

open Table (Prefix)
open Crypto.Reference.KzgCellIndices (indexValue)

open Crypto.HMACSHA256.X86_64 (rangeEvents)

variable {c : Context} {l : Layout} {v : Input} {u w s t : Cpu} {y : Values} {p : Prefix} {i : Nat}

structure Fetch (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (u : Cpu) (i : Nat) (s : Cpu) : Prop extends Cursor c l v p y u i s where
  lt : i < v.commitments.size
  test : Test c s
  lookup : Grants c .lookup (tested s)

def located (s : Cpu) := found (tested s)

theorem Fetch.addr (h : Fetch c l v p y u i s) :
    slot (tested s) = Shifts.indices l v + BitVec.ofNat 64 (8 * i) := by
  obtain ⟨keep,_,_,idx⟩ := h.toCursor.effect h.test
  have number : s.regs.get .rcx = BitVec.ofNat 64 i := by rw [← h.idx]; simp
  rw [slot,keep.2.2.2.1,h.pointer,idx,number,BitVec.ofNat_mul]
  bv_omega

def Fetch.index (h : Fetch c l v p y u i s) :=
  indexValue (v.indices[i]'(h.lt.trans_eq h.bank.room.ready.indices.symm))

theorem Fetch.bound (h : Fetch c l v p y u i s) : h.index < 128 :=
  Shifts.indexBound h.bank.room.ready _

theorem Fetch.liveAfter (h : Fetch c l v p y u i s) : (tested s).ms = none :=
  (h.toCursor.effect h.test).1.2.2.2.2.2.2.2.trans h.live

theorem Fetch.effect (h : Fetch c l v p y u i s) :
    let t := located s
    t.rip = c.base + 1242#64 ∧ Arrays.Keep s t ∧ t.mem = s.mem ∧
    t.regs.get .rcx = BitVec.ofNat 64 i ∧
    t.regs.get .rsi = BitVec.ofNat 64 h.index := by
  obtain ⟨keep,mem,pc,idx⟩ := h.toCursor.effect h.test
  obtain ⟨after,k,m,j,place⟩ := lookup_effect (tested s) (h.liveAfter)
  refine ⟨?_,keep.trans k,m.trans mem,?_,?_⟩
  · rw [located,after,pc,if_pos h.lt,BitVec.add_assoc];rfl
  · rw [located,j,idx,← h.idx]; simp
  · rw [located,place,h.addr,mem,byteView_read64]
    exact Shifts.readIndex h.progress.indices (h.lt.trans_eq h.bank.room.ready.indices.symm)

theorem Fetch.path (h : Fetch c l v p y u i s) :
    Path c (tested s) (Native.eventsFor (code .lookup) (tested s)) (located s) := by
  obtain ⟨keep,mem,pc,_⟩ := h.toCursor.effect h.test
  rw [if_pos h.lt] at pc
  exact replay (c := c) .lookup (tested s) pc (Blocks.sameImage h.image mem)
    h.lookup

theorem Fetch.paired (h : Fetch c l v p y u i s) (g : Fetch c l v p y w i t)
    (same : stack u = stack w) :
    ∃ log, Path c s log (located s) ∧ Path c t log (located t) ∧ log.length = 3 := by
  obtain ⟨log,left,right,n⟩ := h.toCursor.pair g.toCursor same h.test g.test
  have pc := (h.toCursor.effect h.test).2.2.1.trans (g.toCursor.effect g.test).2.2.1.symm
  have eq : Native.eventsFor (code .lookup) (tested s) = Native.eventsFor (code .lookup) (tested t) := by
    rw [lookup_trace (tested s),lookup_trace (tested t),
      pc,h.addr,g.addr]
  refine ⟨_,left.append h.path,right.append (eq.symm ▸ g.path),?_⟩
  rw [List.length_append,n];rfl

#print axioms Fetch.bound
#print axioms Fetch.addr
#print axioms Fetch.effect
#print axioms Fetch.path
#print axioms Fetch.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Shift
