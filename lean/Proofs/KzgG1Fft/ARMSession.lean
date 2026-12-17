import Proofs.BlsFp2Inverse.ARMStage
import Proofs.KzgG1Fft.ARMReplay
import Proofs.KzgG1Fft.ARMMove
import Proofs.KzgG1Fft.ARMResume
import Proofs.KzgG1Fft.Protect

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.ARM64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Cursor (word)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {s t : State} {r : Request} {f : Stack} {base : Address} {c : Cursor} {d m j : Nat}

abbrev States := Bool → State
abbrev Events := List InstructionObservation

structure Session where
  req : Request
  frame : Stack
  base : Address
  entry : States
  captured : States
  layout : Layout req frame
  inputs : ∀ b, req.Inputs (view (entry b))
  space : bias frame = 0

namespace Session
variable (w : Session)

abbrev Parent (b : Bool) := Crypto.ARM64.Linked.LinkedExecution (imageAt w.base)

structure Ready (b : Bool) (s : State) : Prop where
  code : (wrapper w.base).CodeLoaded s.mem
  read : ∀ p, available w.req w.frame p → s.mem.canRead p 1 = true
  write : ∀ p, w.req.writable p ∨ w.frame.area.Contains p → s.mem.canWrite p 1 = true

structure Active (b : Bool) (s : State) : Prop where
  ready : w.Ready b s
  intact : Intact w.req w.frame (view (w.entry b)) (view s)
  saved : ∀ p, w.frame.savedArea.Contains p → (view s).cells p = (view (w.captured b)).cells p

structure At (b : Bool) (s : State) (p : Boundary) : Prop where
  active : w.Active b s
  mark : Mark w.req w.frame w.base s p

structure Copying (b : Bool) (s : State) (c : Cursor) (i : Nat) : Prop where
  active : w.Active b s
  mark : AtWord w.req w.frame w.base s c i

variable {w} {es : Events} {b : Bool} {p : Boundary} {i : Nat}
open Crypto.Kzg.BatchInverse (write_of_perm exec_of_perm)

theorem Ready.path {off : Nat} {ops : List Arm64.Instr} (h : w.Ready b s)
    (checked : Crypto.Poly1305.ARM64.checkStraightLine wrapper off ops = true)
    (site : s.pc = w.base + word off)
    (ok : (runDecoded ops s).status = .Running) :
    w.Parent b s (decodedEvents ops s) (runDecoded ops s) :=
  segment checked site h.code ok

theorem Ready.keep (h : w.Ready b s) (path : w.Parent b s es t) : w.Ready b t := by
  have perm := path.keeps_permissions
  refine ⟨path.keeps_code h.code,?_,
    fun p hp => (write_of_perm perm _ _).trans (h.write p hp)⟩
  intro p hp
  exact Crypto.BlsFp2Inverse.ARM64.keeps_read path p 1 (h.read p hp)


theorem Active.step (a : w.Active b s) (ready : w.Ready b t) (h : Protected w.req w.frame (view s) (view t)) :
    w.Active b t := ⟨ready,a.intact.trans h.toIntact,fun q hq => (h.saved q hq).trans (a.saved q hq)⟩

theorem Active.same (a : w.Active b s) (path : w.Parent b s es t) (e : t.mem = s.mem) :
    w.Active b t := a.step (a.ready.keep path) (.same (by unfold view;rw [e]))

theorem local_perm (path : w.Parent b s es t) : ∀ p, (view t).perm p = (view s).perm p :=
  path.keeps_permissions

theorem At.pcEq {b' : Bool} (a : w.At b s p) (z : w.At b' t p) :
    s.pc = t.pc := a.mark.pc.trans z.mark.pc.symm

theorem At.spEq {b' : Bool} (a : w.At b s p) (z : w.At b' t p) :
    s.sp = t.sp := a.mark.regs.stack.trans z.mark.regs.stack.symm

#print axioms Active.same
end Session

end Crypto.Kzg.G1Fft.ARM64
