import Proofs.KzgVerifyCellKzgProofBatch.X86ExpansionFrame

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Expansion
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Blocks (Context Installed)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView)

open Clear (Bank)
open Crypto.BlsMillerLoop (Unchanged)
variable {c : Context} {s t z u w : Cpu} {log : Log}
  {l : Layout} {v : Input} {p : Table.Prefix}

structure Supply (c : Context) (s : Cpu) where
  first : First c s
  second : ∀ {xs events t}, Natural first xs events t → Nonempty (Second c t)

def budget := 4 + rootBound + 4 + reverseBound

inductive Run (c : Context) (s : Cpu) : Log → Cpu → Prop where
  | done {xs events ys body : Log} {mid out : Cpu}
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
    t.rip = c.base + 1229#64 ∧ Arrays.Keep s t := by
  cases h with
  | done one two => exact ⟨two.back.1,one.back.2.trans two.back.2⟩

theorem Run.result (h : Run c s log t) (b : Bank l v p u s) :
    Bank l v p u t ∧ Shifts.TableReady (l.work + 8) (byteView t.mem) := by
  cases h with
  | done one two =>
    rw [← b.work]
    exact ⟨two.bank (one.bank b),two.domain one⟩

theorem Run.frame (h : Run c s log t) (b : Bank l v p u s) :
    Shifts.Frame l (stack u) (byteView s.mem) (byteView t.mem) := by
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
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Expansion
