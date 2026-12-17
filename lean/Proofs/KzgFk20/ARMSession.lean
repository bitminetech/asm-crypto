import Proofs.BlsFp2Inverse.ARMStage
import Proofs.KzgFk20.ARMFrame
import Proofs.KzgFk20.Pool
import Proofs.KzgFk20.ARMRegisters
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
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm)

abbrev view (s : State) := s.mem
abbrev States := Bool → State
abbrev Events := List InstructionObservation

structure Session where
  req : Request
  frame : Stack
  base : Address
  layout : Layout req frame
  pool : Pool req frame (base + word 6304)
namespace Session
variable (w : Session)

abbrev Parent (b : Bool) := Crypto.ARM64.Linked.LinkedExecution (imageAt w.base)

structure Ready (b : Bool) (s : State) : Prop where
  code : (wrapper w.base).CodeLoaded s.mem
  read : ∀ p, available w.req w.frame p ∨ (Region.mk (w.base + word 6304) 48).Contains p → s.mem.canRead p 1 = true
  write : ∀ p, w.req.writable p ∨ w.frame.area.Contains p → s.mem.canWrite p 1 = true


variable {w} {b b' : Bool} {es fs : Events} {e : Nat}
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



abbrev source (w : Session) := w.base + word 6304

structure At (w : Session) (b : Bool) (s : State) (off e : Nat) : Prop where
  ready : w.Ready b s
  mark : Iteration w.req w.frame w.base off e s

structure Filling (w : Session) (b : Bool) (s : State) (e : Nat) : Prop where
  here : w.At b s (if e < 128 then 172 else 280) e
  one : One (view s) w.source

theorem At.pcEq (h : w.At b s off e) (g : w.At b' t off e) :
    s.pc = t.pc := h.mark.pc.trans g.mark.pc.symm

theorem At.spEq (h : w.At b s off e) (g : w.At b' t off e) :
    s.sp = t.sp := h.mark.stack.trans g.mark.stack.symm

theorem Filling.before (h : w.Filling b s e) (he : e < 128) : w.At b s 172 e := by
  simpa only [if_pos he] using h.here

def Filling.block (h : w.Filling b s e) (he : e < 128) : Pad :=
  w.pool.pad w.layout he h.one

theorem Filling.beginPad (h : w.Filling b s e) (he : e < 128) : PadEntry s (h.block he) :=
  (h.before he).mark.padEntry rfl rfl rfl

theorem Filling.permit (h : w.Filling b s e) (he : e < 128) :
    (h.block he).Rights := by
  have rights := w.pool.rights w.layout he h.one (fun q hq => h.here.ready.read q (.inr hq))
    (fun q hq => h.here.ready.write q (.inl hq))
  exact rights

end Session

end Crypto.Kzg.Fk20.ARM64
