import Proofs.KzgVerifyCellKzgProofBatch.InterpolationReady
import Proofs.KzgVerifyCellKzgProofBatch.X86IntegrateFrame

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Integrate
open Blocks (Context Installed)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

open EthLib.Cryptography.Kzg (CosetEvals)
variable {es : Array CosetEvals}
variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : Cpu}

open Crypto.Kzg.G1Lincomb.X86_64 (Events)
open EthLib.Cryptography.Bls (Fr)
variable {r : Request c s} {log xs : Events}
attribute [local irreducible] entered args tested target

structure Complete (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (es : Array CosetEvals) (u : Cpu) (i : Nat) (t : Cpu) : Prop where
  pc : t.rip = c.base + 1382#64
  bank : Clear.Bank l v p u t
  pointer : (byteView t.mem).read64 ((stack u).body + 192#64) = (CellRow.make l v i).poly.base
  idx : (Rows.index t).toNat = i
  live : t.ms = none
  data : ∃ sum coeff, Accumulator.ReadyRow l v y es i sum coeff (byteView t.mem)

theorem Visit.localStore (h : Visit c l v p y es u i s) :
    Unchanged (Accumulator.saved (stack u) 192 l v i (byteView s.mem)) (byteView (entered c s).mem)
      (stack u).localFrame := by
  intro q hit
  refine (h.linkFrame q (fun bad => Stack.link_local h.cursor.bank.room.space.room q ⟨bad,hit⟩)).trans ?_
  rw [h.ready.2.1,Crypto.X86_64.byteView_write64]
  rfl

structure Interpolation (h : Visit c l v p y es u i s) (r : Request c s)
    (xs log : Events) (t : Cpu) : Prop where
  path : Path c s xs (entered c s)
  count : xs.length = 12
  child : Run r log t
  held : ∀ q, (stack u).full.Contains q ∨ (l.scratch v).Contains q → r.holds q

variable {h : Visit c l v p y es u i s}

theorem Interpolation.result (z : Interpolation h r xs log t) :
    Complete c l v p y es u i t := by
  have room := h.cursor.bank.room
  have frame := h.frame z.child z.held
  have saved : Unchanged (Accumulator.saved (stack u) 192 l v i (byteView s.mem)) (byteView t.mem)
      (stack u).localFrame :=
    fun q hit => (frame.localFrame room q hit).trans (h.localStore q hit)
  have fit : 192 + 8 ≤ (stack u).localFrame.bytes := by change _ ≤ 248; decide
  have bank := h.cursor.bank.move (h.saved z.child)
    (fun n small => Accumulator.saved_word room fit saved n (by omega))
  refine ⟨h.resume z.child,bank,Accumulator.pointer room fit saved,
    ?_,z.child.returned.live,
    frame.ready room h.cursor.progress h.source h.inputFrame (h.complete z.child)⟩
  have eq : Rows.index t = Rows.index s := by
    rw [Rows.index,Rows.index,Rows.addr,Rows.addr,bank.sp,h.cursor.bank.sp,byteView_read64,byteView_read64]
    exact Accumulator.saved_word room fit saved 104 (by decide)
  rw [eq,h.cursor.idx]

theorem Interpolation.paired (first : Visit c l v p y es u i s) (second : Visit c l v p y es w i t)
    (same : stack u = stack w) (one : Request c s) (two : Request c t)
    (a : ∀ q, (stack u).full.Contains q ∨ (l.scratch v).Contains q → one.holds q)
    (b : ∀ q, (stack w).full.Contains q ∨ (l.scratch v).Contains q → two.holds q) :
    ∃ xs log m n, Interpolation first one xs log m ∧ Interpolation second two xs log n := by
  obtain ⟨xs,left,right,count⟩ := first.paired second same
  obtain ⟨log,m,n,before,after⟩ := first.child_pair second same one two
  exact ⟨xs,log,m,n,⟨left,count,before,a⟩,⟨right,count,after,b⟩⟩

#print axioms Visit.localStore
#print axioms Interpolation.result
#print axioms Interpolation.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Integrate
