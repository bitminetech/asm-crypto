import Proofs.P256Sign.X86PowerCall
import Proofs.P256Sign.X86PointKeep

namespace Crypto.P256.Sign.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Baseline (Authority)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad.ARM64 (Readable)

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
attribute [local irreducible] scalarEntry scalarSetup scalarEvents PowerCall.invocation

structure PowerStart (os : SignImage.X86_64.System) (base : BitVec 64) (a : Authority) (s : Cpu) (v : Cell → Nat) : Prop where
  access : ScalarAccess os base a 6 s
  state : ScalarState (byteView s.mem) (s.regs.get .rsp) 6 v
  env : PowerAccess os base (s.regs.get .rsp) (s.regs.get .r15) a (scalarEntry os 6 s)

variable {os base a s v t}

theorem PowerStart.call (h : PowerStart os base a s v) :
    PowerCall os base (s.regs.get .rsp) (s.regs.get .r15) a (scalarEntry os 6 s) v :=
  ⟨h.env,h.access.positions,h.access.values h.state⟩

noncomputable def PowerStart.trace (h : PowerStart os base a s v) :=
  (scalarEvents os 6 s) ++ h.call.invocation.trace

structure PowerPath (os : SignImage.X86_64.System) (base : BitVec 64) (a : Authority) (s : Cpu) (v : Cell → Nat) (t : Cpu) : Prop where
  start : PowerStart os base a s v
  launch : Crypto.X86_64.Linked.LinkedReplay (family os base) a s (scalarEvents os 6 s) (scalarEntry os 6 s)
  child : Crypto.X86_64.Linked.LinkedReplay (PointAffine.X86_64.family (base + destination os .affine)) a (scalarEntry os 6 s) start.call.invocation.trace t
  effect : PointAffine.X86_64.SignOrder.Powered (scalarEntry os 6 s) t (v .t2)

theorem PowerStart.path (h : PowerStart os base a s v) : ∃ t, PowerPath os base a s v t := by
  obtain ⟨t,path,effect⟩ := h.call.run
  exact ⟨t,h,scalar_replay h.access,path,effect⟩

theorem PowerPath.update (h : PowerPath os base a s v t) :
    BufferUpdate (byteView s.mem) (byteView t.mem) (s.regs.get .rsp) 920 904 32 := by
  have w := h.start.env.data.shape.space
  have pos := h.start.access.positions
  have call := h.start.access.called
  have prep := h.start.access.setup
  have se : Crypto.Secp256k1.ModPow.X86_64.stack (scalarEntry os 6 s) = substack (s.regs.get .rsp) 8 208 := by
    rw [Crypto.Secp256k1.ModPow.X86_64.stack,pos.stack]; rfl
  have oe : Crypto.Secp256k1.ModPow.X86_64.destination (scalarEntry os 6 s) = slotAt (s.regs.get .rsp) 904 32 := by
    rw [Crypto.Secp256k1.ModPow.X86_64.destination,pos.output]; rfl
  have out := h.effect.memory
  rw [se,oe] at out
  apply BufferUpdate.child w (by decide) (link := 8) (bytes := 208) (by decide)
  intro p stack output ret
  have same : (byteView t.mem).cells p = (byteView (scalarEntry os 6 s).mem).cells p := by
    simp only [byteView,Arm64.Memory.ofFn,out p stack output]
  rw [same,call.memory,prep.memory,Crypto.X86_64.byteView_write64,prep.saved .rsp (by decide) (by decide) (by decide) (by decide)]
  apply Crypto.ARM64.Imported.write64_cells_outside
  have fit := (w.stack 0 8 (by decide)).1
  rw [Space.link_slot] at fit ret
  exact Crypto.ARM64.Imported.caller_outside_delta _ fit p ret

theorem PowerPath.result (h : PowerPath os base a s v t) : ScalarResult base 6 s t v := by
  have pos := h.start.access.positions
  have call := h.start.access.called
  have prep := h.start.access.setup
  have update := h.update
  have out := h.effect
  have state : ScalarState (byteView t.mem) (s.regs.get .rsp) ((6 : Fin 9).val+1) (scalarStep v 6) := by
    apply ScalarState.advance 6 h.start.state update
    have step := ScalarState.power (j := 6) h.start.state rfl
    rw [h.start.state.read] at step
    have got := out.value
    simp only [Crypto.Secp256k1.ModPow.X86_64.destination,x86_limbs,pos.output] at got
    exact got.trans step
  exact {
    pc := out.pc.trans pos.link
    stack := by rw [out.stack,pos.stack]; bv_omega
    live := out.live
    direction := congrArg (fun z => z.2.2.2.2.2) (h.child.keeps_platform.trans h.launch.keeps_platform)
    valid := out.input.trans ((call.saved .rbp (by decide)).trans
      (prep.saved .rbp (by decide) (by decide) (by decide) (by decide)))
    winner := out.r12.trans ((call.saved .r12 (by decide)).trans
      (prep.saved .r12 (by decide) (by decide) (by decide) (by decide)))
    counter := out.r13.trans ((call.saved .r13 (by decide)).trans
      (prep.saved .r13 (by decide) (by decide) (by decide) (by decide)))
    pool := out.modulus.trans ((call.saved .r15 (by decide)).trans
      (prep.saved .r15 (by decide) (by decide) (by decide) (by decide)))
    output := out.r14.trans ((call.saved .r14 (by decide)).trans
      (prep.saved .r14 (by decide) (by decide) (by decide) (by decide)))
    update := update
    state := state }

theorem PowerStart.paired {other v₂} (h : PowerStart os base a s v)
    (g : PowerStart os base other t v₂)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (pool : s.regs.get .r15 = t.regs.get .r15) :
    h.trace = g.trace := by
  apply congrArg₂ List.append (scalar_public h.access g.access stack)
  have pair {sp pool sp' pool' u w} (l : PowerCall os base sp pool a u v)
      (k : PowerCall os base sp' pool' other w v₂) (hs : sp = sp') (hp : pool = pool') :
      l.invocation.trace = k.invocation.trace := by
    subst sp' pool'
    exact l.paired k
  exact pair h.call g.call stack pool

end Crypto.P256.Sign.X86_64
