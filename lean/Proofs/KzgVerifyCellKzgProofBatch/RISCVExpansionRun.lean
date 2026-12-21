import Proofs.KzgVerifyCellKzgProofBatch.RISCVExpansionFrame

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Expansion
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Blocks (Context Installed Path)
open Crypto.RISCV64 (CPU Access Instruction)
open Crypto.Poly1305.RISCV64 (Op execute observations)

open Clear (Bank)
open Crypto.BlsMillerLoop (Unchanged)
variable {c : Context} {s t z u w : CPU} {log : Log}
  {l : Layout} {v : Input} {p : Table.Prefix}

structure Supply (c : Context) (s : CPU) where
  first : First c s
  second : ∀ {xs events t}, Natural first xs events t → Nonempty (Second c t)

def budget := 6 + rootBound + 6 + reverseBound

inductive Run (c : Context) (s : CPU) : Log → CPU → Prop where
  | done {xs events ys body : Log} {mid out : CPU}
      {j : First c s} {k : Second c mid}
      (roots : Natural j xs events mid) (reverse : Reversal k ys body out) :
      Run c s (xs ++ events ++ ys ++ body) out

theorem Run.length (h : Run c s log t) : log.length ≤ budget := by
  cases h with
  | done one two =>
    have a := one.count
    have b := one.bound
    have d := two.count
    have e := two.bound
    simp only [List.length_append,budget]
    omega

theorem Run.returned (h : Run c s log t) :
    t.pc = c.base + 794#64 ∧ Arrays.Keep s t := by
  cases h with
  | done one two => exact ⟨two.back.1,one.back.2.trans two.back.2⟩

theorem Run.result (h : Run c s log t) (b : Bank l v p u s) :
    Bank l v p u t ∧ Shifts.TableReady (l.work + 8) t.mem := by
  cases h with
  | done one two =>
    rw [← b.work]
    exact ⟨two.bank (one.bank b),two.domain one⟩

theorem Run.frame (h : Run c s log t) (b : Bank l v p u s) :
    Shifts.Frame l (stack u) s.mem t.mem := by
  cases h with
  | done one two =>
    have first := one.frame b
    have last := two.frame (one.bank b)
    exact ⟨fun q a d e => (last.writes q a d e).trans (first.writes q a d e)⟩

theorem Supply.paired (a : Supply c s) (b : Supply c t)
    (left : Bank l v p u s) (right : Bank l v p w t) (same : stack u = stack w) :
    ∃ log m n, Run c s log m ∧ Run c t log n := by
  have sp := left.sp.trans ((congrArg Crypto.BlsMillerLoop.Stack.body same).trans right.sp.symm)
  obtain ⟨xs,events,_,_,one,two⟩ := a.first.pair b.first sp (left.work.trans right.work.symm)
  obtain ⟨j⟩ := a.second one
  obtain ⟨k⟩ := b.second two
  obtain ⟨ys,body,m,n,h,g⟩ := j.pair k
    (one.back.2.1.trans (sp.trans two.back.2.1.symm))
    ((one.bank left).work.trans (two.bank right).work.symm)
  exact ⟨_,m,n,.done one h,.done two g⟩

#print axioms Run.length
#print axioms Run.returned
#print axioms Run.result
#print axioms Run.frame
#print axioms Supply.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Expansion
