import Proofs.KzgFk20.ARMLaunch
import Proofs.KzgFk20.PadSpec

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : State} {c : Pad} {i j k off : Nat}

open Crypto.Baseline (Region)
open EthLib.Cryptography.Kzg (TrustedSetup)
namespace Session
variable {w : Session} {b b' : Bool} {es fs : Events} {e : Nat}
open Crypto.Kzg.BatchInverse (Outside Stack)
variable {op : Site} {v : State}

def startState (w : Session) (s : State) := entered .extended (captured s)
def startEvents (w : Session) (s : State) := entryEvents s ++ jumpTrace .extended (captured s)

structure Opened (w : Session) (b : Bool) (s u : State) (es : Events) : Prop where
  path : w.Parent b s es u
  push : w.Pushed b .extended (captured s) u
  saved : Saved s u
  outside : Outside w.frame.area (view s) (view u)
  input : u.readReg64 .x0 = w.req.coeff
  extended : u.readReg64 .x1 = w.req.work
  table : u.readReg64 .x2 = w.req.table.base
  output : u.readReg64 .x3 = w.req.result

theorem Initial.opened (a : w.Initial b s) :
    w.Opened b s (w.startState s) (w.startEvents s) := by
  obtain ⟨path,init,ready,frame⟩ := a.reserve
  have pos : (captured s).pc = w.base + word (Crypto.Kzg.Fk20.ARM64.site .extended) := by
    rw [init.pc,a.site];rfl
  have push := ready.push (op := .extended) (a.held init) pos
  refine ⟨path.append push.path,push,?_,?_,?_,?_,?_,?_⟩
  · intro p hp
    have eq : view (captured s) = savedMemory s := by unfold view;rw [init.memory];rfl
    change (view (w.startState s)).cells p = _
    exact (push.preserved.saved p (by rw [a.frame];exact hp)).trans (by rw [eq])
  · exact fun p hp => (push.store p (mt (w.layout.child p) hp)).trans (frame p hp)
  · rw [a.request];exact push.a0.trans init.first
  · rw [a.request];exact push.a1.trans init.second
  · rw [a.request];exact push.a2.trans init.third
  · rw [a.request];exact push.a3.trans init.fourth

theorem Initial.paired (a : w.Initial b s) (g : w.Initial b' t) :
    w.startEvents s = w.startEvents t ∧ (w.startEvents s).length ≤ 29 := by
  have front := entry_public a g
  have x := a.reserve.2.1
  have y := g.reserve.2.1
  have pc : (captured s).pc = (captured t).pc := by rw [x.pc,y.pc,a.site,g.site]
  have sp := (a.held x).stack.trans (g.held y).stack.symm
  have back := jump_public .extended pc sp
  unfold startEvents
  refine ⟨by rw [front.1,back],?_⟩
  rw [List.length_append]
  exact Nat.add_le_add front.2 (le_refl 1)

theorem Opened.resume (a : w.Opened b s u es) (ret : ChildReturn u t) (ready : w.Ready b t) :
    w.Parent b t (decodedEvents shiftStart t) (runDecoded shiftStart t) ∧
    w.At b (runDecoded shiftStart t) 80 1 ∧
    view (runDecoded shiftStart t) = view t := by
  obtain ⟨held,pc⟩ := a.push.recover ret
  exact ready.shiftStart held pc

#print axioms Initial.opened
#print axioms Initial.paired

end Session

end Crypto.Kzg.Fk20.ARM64
