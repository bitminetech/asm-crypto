import Proofs.BlsHashToG2Point.ARMPrologue

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.ARM64.Wrapper

open Arm64 (State)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open Crypto.BlsG2Neg.ARM64 (replay_observes)

structure HeaderAccess (s : State) : Prop where
  length : s.mem.canWrite (s.readReg64 .x21) 8 = true
  output : s.mem.canWrite (s.readReg64 .x21+8#64) 8 = true
  msg : s.mem.canRead (s.readReg64 .x0+16#64) 8 = true
  dst : s.mem.canRead (s.readReg64 .x1+16#64) 8 = true
  scratch : s.mem.canWrite (s.readReg64 .x21+1704#64) 8 = true

theorem header_linked {base : Address} (s : State) (pc : s.pc = base + 36#64)
    (live : s.status = .Running) (image : (imageAt base .wrapper).CodeLoaded s.mem)
    (h : HeaderAccess s) : LinkedExecution (imageAt base) s (headerEvents s) (headerState s) := by
  have step := header_step s h.length h.output h.msg h.dst h.scratch
  have observed := header_events s h.length h.output h.msg h.dst h.scratch
  obtain ⟨ev,run⟩ := fragment_replay header_checked pc image (by rw [step];exact live)
  have path := replay_linked (imageAt := imageAt base) (routine := Image.wrapper) run
    (checkStraightLine_permitted header_checked)
  rw [replay_observes run,observed,step] at path
  exact path

#print axioms header_linked

end Crypto.BlsHashToG2Point.ARM64.Wrapper
