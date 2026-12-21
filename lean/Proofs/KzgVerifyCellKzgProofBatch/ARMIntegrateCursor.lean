import Proofs.KzgVerifyCellKzgProofBatch.ARMIntegrateControl

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Integrate
open Blocks (Context Installed Path)
open Arm64 Crypto.ARM64.Imported

open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals)

open Crypto.HMACSHA256.ARM64 (decodedEvents)

structure Cursor (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values) (es : Array CosetEvals)
    (u : State) (i : Nat) (s : State) : Prop where
  pc : s.pc = c.base + 1128#64
  image : Installed c s
  bank : Clear.Bank l v p u s
  progress : Accumulator.Progress l v y es i s.mem
  sum : s.readReg64 .x28 = (Accumulator.area l v).base
  idx : (s.readReg64 .x27).toNat = i
  live : s.status = .Running

variable {c : Context} {l : Layout} {v : Input} {u w s t : State} {y : Values} {es : Array CosetEvals} {p : Prefix} {i : Nat}

theorem start (d : Reset.Done c l v p u s) (source : Accumulator.Progress l v y es 0 s.mem) :
    Cursor c l v p y es u 0 s := by
  refine ⟨d.pc,d.image,d.bank,source,d.sum,?_,d.live⟩
  rw [d.first];rfl

def tested (s : State) := runDecoded (code .test) s

theorem Cursor.effect (h : Cursor c l v p y es u i s) :
    Arrays.Keep s (tested s) ∧ (tested s).mem = s.mem ∧
    (tested s).pc = c.base + (if i < v.commitments.size then 1136#64 else 1260#64) ∧
    (tested s).readReg64 .x28 = s.readReg64 .x28 ∧
    (tested s).readReg64 .x27 = s.readReg64 .x27 := by
  rw [tested,Control.branch,h.idx,h.bank.count,h.pc]
  split <;> simp only [Arrays.Keep,State.setPC,State.setPState,State.readReg64,BitVec.add_assoc,and_self,true_and,and_true] <;> rfl

theorem Cursor.path (h : Cursor c l v p y es u i s) :
    Path c s (decodedEvents (code .test) s) (tested s) := by
  exact replay (c := c) .test s h.pc h.image ((h.effect).1.2.2.2.2.2.2.2.2.2.trans h.live)

theorem Cursor.pair (h : Cursor c l v p y es u i s) (g : Cursor c l v p y es w i t)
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
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Integrate
