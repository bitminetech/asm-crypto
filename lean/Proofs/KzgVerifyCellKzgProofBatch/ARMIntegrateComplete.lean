import Proofs.KzgVerifyCellKzgProofBatch.InterpolationReady
import Proofs.KzgVerifyCellKzgProofBatch.ARMIntegrateFrame

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Integrate
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open EthLib.Cryptography.Kzg (CosetEvals)
variable {es : Array CosetEvals}
variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : State}

open Crypto.Kzg.G1Lincomb.ARM64 (Events)
open EthLib.Cryptography.Bls (Fr)
variable {r : Request c s} {log xs : Events}
attribute [local irreducible] entered args tested target

structure Complete (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (es : Array CosetEvals) (u : State) (i : Nat) (t : State) : Prop where
  pc : t.pc = c.base + 1164#64
  bank : Clear.Bank l v p u t
  pointer : t.mem.read64 ((stack u).body + 104#64) = (CellRow.make l v i).poly.base
  counters : t.readReg64 .x27 = BitVec.ofNat 64 i ∧ t.readReg64 .x28 = (Accumulator.area l v).base
  live : t.status = .Running
  data : ∃ sum coeff, Accumulator.ReadyRow l v y es i sum coeff t.mem

theorem Visit.localStore (h : Visit c l v p y es u i s) :
    Unchanged (Accumulator.saved (stack u) 104 l v i s.mem) (entered c s).mem
      (stack u).localFrame := by
  intro q hit
  have mem : (entered c s).mem = (args (tested s)).mem := by
    have eq (b : CellRoutine.Call) (z : State) : (Calls.entered b c.base z).mem = z.mem := by
      rfl
    unfold entered launch
    exact eq _ _
  rw [mem,h.ready.2.1]
  rfl

structure Interpolation (h : Visit c l v p y es u i s) (r : Request c s)
    (xs log : Events) (t : State) : Prop where
  path : Path c s xs (entered c s)
  count : xs.length = 9
  child : Run r log t
  held : ∀ q, (stack u).full.Contains q ∨ (l.scratch v).Contains q → r.holds q

variable {h : Visit c l v p y es u i s}

theorem Interpolation.result (z : Interpolation h r xs log t) :
    Complete c l v p y es u i t := by
  have room := h.cursor.bank.room
  have frame := h.frame z.child z.held
  have saved : Unchanged (Accumulator.saved (stack u) 104 l v i s.mem) t.mem
      (stack u).localFrame :=
    fun q hit => (frame.localFrame room q hit).trans (h.localStore q hit)
  have fit : 104 + 8 ≤ (stack u).localFrame.bytes := by change _ ≤ 240; decide
  have bank := h.cursor.bank.move (h.saved z.child)
    (fun n small => Accumulator.saved_word room fit saved n (by omega))
  refine ⟨h.resume z.child,bank,Accumulator.pointer room fit saved,
    h.counters z.child,z.child.returned.live,
    frame.ready room h.cursor.progress h.source h.inputFrame (h.complete z.child)⟩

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
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Integrate
