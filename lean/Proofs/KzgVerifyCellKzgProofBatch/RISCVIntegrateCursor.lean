import Proofs.KzgVerifyCellKzgProofBatch.RISCVIntegrateControl

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Integrate
open Blocks (Context Installed Path)
open Crypto.RISCV64 (CPU Instruction)
open Crypto.Poly1305.RISCV64 (execute Op)

open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals)

open Crypto.Poly1305.RISCV64 (observations)

structure Cursor (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values) (es : Array CosetEvals)
    (u : CPU) (i : Nat) (s : CPU) : Prop where
  pc : s.pc = c.base + 878#64
  image : Installed c s
  bank : Clear.Bank l v p u s
  progress : Accumulator.Progress l v y es i s.mem
  sum : s.reg 26 = (Accumulator.area l v).base
  idx : (s.reg 25).toNat = i

variable {c : Context} {l : Layout} {v : Input} {u w s t : CPU} {y : Values} {es : Array CosetEvals} {p : Prefix} {i : Nat}

theorem start (d : Reset.Done c l v p u s) (source : Accumulator.Progress l v y es 0 s.mem) :
    Cursor c l v p y es u 0 s := by
  refine ⟨d.pc,d.image,d.bank,source,d.sum,?_⟩
  rw [d.first];rfl

def tested (s : CPU) := execute (code .test) s

theorem Cursor.effect (h : Cursor c l v p y es u i s) :
    Arrays.Keep s (tested s) ∧ (tested s).mem = s.mem ∧
    (tested s).pc = c.base + (if i < v.commitments.size then 882#64 else 988#64) ∧
    (tested s).reg 26 = s.reg 26 ∧
    (tested s).reg 25 = s.reg 25 := by
  rw [tested,Control.branch,h.idx,h.bank.count,h.pc]
  split <;> simp only [Arrays.Keep,CPU.reg,BitVec.add_assoc,and_self,true_and,and_true] <;> rfl

theorem Cursor.path (h : Cursor c l v p y es u i s) :
    Path c s (observations (code .test) s) (tested s) := by
  exact replay (c := c) .test s h.pc h.image ⟨rfl,trivial⟩

theorem Cursor.pair (h : Cursor c l v p y es u i s) (g : Cursor c l v p y es w i t)
    (_same : stack u = stack w) :
    ∃ log, Path c s log (tested s) ∧ Path c t log (tested t) ∧ log.length = 1 := by
  have pc := h.pc.trans g.pc.symm
  have eq := (Control.same_trace s t pc).1
  exact ⟨_,h.path,eq.symm ▸ g.path,rfl⟩

#print axioms start
#print axioms Cursor.effect
#print axioms Cursor.path
#print axioms Cursor.pair
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Integrate
