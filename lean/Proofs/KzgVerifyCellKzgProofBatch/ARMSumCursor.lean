import Proofs.KzgVerifyCellKzgProofBatch.ARMSumControl

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Sum
open Blocks (Context Installed Path)
open Arm64 Crypto.ARM64.Imported

open Table (Prefix)

open Crypto.HMACSHA256.ARM64 (decodedEvents)

structure Cursor (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (u : State) (i : Nat) (s : State) : Prop where
  pc : s.pc = c.base + 868#64
  image : Installed c s
  bank : Clear.Bank l v p u s
  totals : Totals.Stored l v p y i s.mem
  source : Totals.Source l v p y s.mem
  idx : (s.readReg64 .x27).toNat = i
  live : s.status = .Running

variable {c : Context} {l : Layout} {v : Input} {u w s t : State} {y : Values} {p : Prefix} {i : Nat}

theorem start (d : Clear.Done c l v p y u s) (source : Totals.Source l v p y s.mem) :
    Cursor c l v p y u 0 s := by
  refine ⟨d.pc,d.image,d.bank,d.totals,source,?_,d.live⟩
  rw [d.first];rfl

def tested (s : State) := runDecoded (code .test) s

theorem Cursor.effect (h : Cursor c l v p y u i s) :
    Arrays.Keep s (tested s) ∧ (tested s).mem = s.mem ∧
    (tested s).pc = c.base + (if i < v.commitments.size then 876#64 else 936#64) ∧
    (tested s).readReg64 .x27 = s.readReg64 .x27 := by
  rw [tested,Control.branch,h.idx,h.bank.count,h.pc]
  split <;> simp only [Arrays.Keep,State.setPC,State.setPState,State.readReg64,BitVec.add_assoc,and_self,true_and,and_true] <;> rfl

theorem Cursor.path (h : Cursor c l v p y u i s) :
    Path c s (decodedEvents (code .test) s) (tested s) := by
  exact replay (c := c) .test s h.pc h.image ((h.effect).1.2.2.2.2.2.2.2.2.2.trans h.live)

theorem Cursor.pair (h : Cursor c l v p y u i s) (g : Cursor c l v p y w i t)
    (same : stack u = stack w) :
    ∃ log, Path c s log (tested s) ∧ Path c t log (tested t) ∧ log.length = 2 := by
  have pc := h.pc.trans g.pc.symm
  have sp := h.bank.sp.trans ((congrArg Crypto.BlsMillerLoop.Stack.body same).trans g.bank.sp.symm)
  have idx := BitVec.eq_of_toNat_eq (h.idx.trans g.idx.symm)
  have count := BitVec.eq_of_toNat_eq (h.bank.count.trans g.bank.count.symm)
  have eq := (Control.same_trace s t pc sp idx count).1
  exact ⟨_,h.path,eq.symm ▸ g.path,rfl⟩

#print axioms start
#print axioms Cursor.effect
#print axioms Cursor.path
#print axioms Cursor.pair
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Sum
