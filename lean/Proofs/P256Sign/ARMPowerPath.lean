import Proofs.P256Sign.ARMPowerCall
import Proofs.P256Sign.ARMPointKeep

namespace Crypto.P256.Sign.ARM64
open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad.ARM64 (Readable)

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
attribute [local irreducible] scalarEntry scalarSetup scalarEvents PowerCall.invocation

structure PowerStart (os : SignImage.ARM64.System) (base : BitVec 64) (s : State) (v : Cell → Nat) : Prop where
  access : ScalarAccess os base 6 s
  state : ScalarState s.mem (s.sp) 6 v
  env : PowerAccess os base (s.sp) (s.readReg64 .x26) (scalarEntry os 6 s)

variable {os base s v t}

theorem PowerStart.call (h : PowerStart os base s v) :
    PowerCall os base (s.sp) (s.readReg64 .x26) (scalarEntry os 6 s) v :=
  ⟨h.env,h.access.positions,h.access.values h.state⟩

noncomputable def PowerStart.trace (h : PowerStart os base s v) :=
  (scalarEvents os 6 s) ++ h.call.invocation.trace

structure PowerPath (os : SignImage.ARM64.System) (base : BitVec 64) (s : State) (v : Cell → Nat) (t : State) : Prop where
  start : PowerStart os base s v
  launch : Crypto.ARM64.Linked.LinkedExecution (program os base) s (scalarEvents os 6 s) (scalarEntry os 6 s)
  child : Crypto.ARM64.Linked.LinkedExecution (PointAffine.ARM64.imageAt (base + destination os .affine)) (scalarEntry os 6 s) start.call.invocation.trace t
  effect : PointAffine.ARM64.SignOrder.Powered (base + destination os .affine) (scalarEntry os 6 s) t (v .t2)

theorem PowerStart.path (h : PowerStart os base s v) : ∃ t, PowerPath os base s v t := by
  obtain ⟨t,path,effect⟩ := h.call.run
  exact ⟨t,h,scalar_replay h.access,path,effect⟩

theorem PowerPath.update (h : PowerPath os base s v t) :
    BufferUpdate s.mem t.mem (s.sp) 928 904 32 := by
  have w := h.start.env.data.shape.space
  have pos := h.start.access.positions
  have call := h.start.access.called
  have prep := h.start.access.setup
  have se : Crypto.Secp256k1.ModPow.ARM64.stack (scalarEntry os 6 s) = substack (s.sp) 0 192 := by
    rw [Crypto.Secp256k1.ModPow.ARM64.stack,pos.stack,Space.stack_zero]
  have oe : Crypto.Secp256k1.ModPow.ARM64.destination (scalarEntry os 6 s) = slotAt (s.sp) 904 32 := by
    rw [Crypto.Secp256k1.ModPow.ARM64.destination,pos.output]; rfl
  have out := h.effect.memory
  simp only [Crypto.Secp256k1.ModPow.ARM64.scopeAt] at out
  rw [se,oe] at out
  apply BufferUpdate.child w (by decide) (link := 0) (bytes := 192) (by decide)
  intro p stack output _
  rw [out p (fun hit => hit.elim stack output),call.memory,prep.memory]

theorem PowerPath.result (h : PowerPath os base s v t) : ScalarResult base 6 s t v := by
  have pos := h.start.access.positions
  have call := h.start.access.called
  have prep := h.start.access.setup
  have update := h.update
  have out := h.effect
  have state : ScalarState t.mem (s.sp) ((6 : Fin 9).val+1) (scalarStep v 6) := by
    apply ScalarState.advance 6 h.start.state update
    have step := ScalarState.power (j := 6) h.start.state rfl
    rw [h.start.state.read] at step
    have got := out.value
    simp only [pos.output] at got
    exact got.trans step
  exact {
    pc := out.pc.trans pos.link
    stack := out.frame.stack.trans pos.stack
    live := out.live
    valid := (out.valid).trans ((call.saved 22 (by decide)).trans
      (prep.saved 22 (by decide)))
    winner := (out.frame.x23).trans ((call.saved 23 (by decide)).trans
      (prep.saved 23 (by decide)))
    counter := (out.frame.x24).trans ((call.saved 24 (by decide)).trans
      (prep.saved 24 (by decide)))
    pool := (out.frame.x26).trans ((call.saved 26 (by decide)).trans
      (prep.saved 26 (by decide)))
    output := (out.frame.modulus).trans ((call.saved 21 (by decide)).trans
      (prep.saved 21 (by decide)))
    platform := ((PointAffine.ARM64.platform_frame h.child).platform).trans ((call.saved 18 (by decide)).trans
      (prep.saved 18 (by decide)))
    update := update
    state := state
    window := h.start.env.affine.window.keep (linked_grants h.child) }

theorem PowerStart.paired {v₂} (h : PowerStart os base s v)
    (g : PowerStart os base t v₂)
    (stack : s.sp = t.sp) (pool : s.readReg64 .x26 = t.readReg64 .x26) :
    h.trace = g.trace := by
  apply congrArg₂ List.append (scalar_public h.access g.access stack)
  have pair {sp pool sp' pool' u w} (l : PowerCall os base sp pool u v)
      (k : PowerCall os base sp' pool' w v₂) (hs : sp = sp') (hp : pool = pool') :
      l.invocation.trace = k.invocation.trace := by
    subst sp' pool'
    exact l.paired k
  exact pair h.call g.call stack pool

end Crypto.P256.Sign.ARM64
