import Proofs.KzgFk20.X86Launch
import Proofs.KzgFk20.PadSpec
import Proofs.BlsG1Mul.X86InfinityTrace

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.X86_64
open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace observes_eq parent_trace_append)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : Cpu} {c : Pad} {i j k off : Nat}

open Crypto.Baseline (Region)
open EthLib.Cryptography.Kzg (TrustedSetup)
namespace Session
variable {w : Session} {b b' : Bool} {es fs : Events} {e : Nat}
open Crypto.Kzg.BatchInverse (Outside Stack)
variable {op : Site} {v : Cpu}

def startState (w : Session) (s : Cpu) := entered w.adx w.base .extended (captured s)
def startEvents (w : Session) (s : Cpu) := entryEvents s ++ jumpTrace w.adx .extended (captured s)

structure Opened (w : Session) (b : Bool) (s u : Cpu) (es : Events) : Prop where
  path : w.Parent b s es u
  push : w.Pushed b .extended (captured s) u
  saved : Saved s u
  outside : Outside w.frame.area (view s) (view u)
  input : u.regs.get .rdi = w.req.coeff
  extended : u.regs.get .rsi = w.req.work
  table : u.regs.get .rdx = w.req.table.base
  output : u.regs.get .rcx = w.req.result

theorem Initial.opened (a : w.Initial b s) (ad : Targets w) :
    w.Opened b s (w.startState s) (w.startEvents s) := by
  obtain ⟨path,init,ready,frame⟩ := a.reserve
  have pos : (captured s).rip = w.base + word (Crypto.Kzg.Fk20.X86_64.site .extended) := by
    rw [init.pc,a.site];rfl
  have push := ready.push (op := .extended) (a.held init) pos (ad.target .extended) ad.room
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
  have pc : (captured s).rip = (captured t).rip := by rw [x.pc,y.pc,a.site,g.site]
  have sp := (a.held x).stack.trans (g.held y).stack.symm
  have back := jump_public w.adx .extended pc sp
  unfold startEvents
  refine ⟨by rw [front.1,back],?_⟩
  rw [List.length_append]
  exact Nat.add_le_add front.2 (le_refl 1)

theorem Opened.resume (a : w.Opened b s u es) (ret : ChildReturn u t) (ready : w.Ready b t) :
    w.Parent b t (parentTrace shiftStart t) (execute shiftStart t) ∧
    w.At b (execute shiftStart t) 57 1 ∧
    view (execute shiftStart t) = view t := by
  obtain ⟨held,pc⟩ := a.push.recover ret
  exact ready.shiftStart held pc

#print axioms Initial.opened
#print axioms Initial.paired

end Session

end Crypto.Kzg.Fk20.X86_64
