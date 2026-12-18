import Proofs.BlsHashToG2Point.X86Step

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.X86_64.Stages

open Crypto.Baseline
open X86
open Crypto.X86_64 (Event byteView)
open Crypto.BlsG2Double.X86_64 (hasADX FeatureProfile)
variable [FeatureProfile]
open Crypto.X86_64 (platformState)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Neg.X86_64 (replay_observes)
open Crypto.BlsG1Uncompress.X86_64 (DataGrants)

def reset (s : Cpu) := {s with regs := s.regs.set .rax 0#64,rip := s.rip + 5#64}
def resetEvents (base _top : Val) : List Event := [(base + 273#64,statusOp,[])]

variable {l : Layout} {base top : BitVec 64} {auth : Authority} {a s t u v : Cpu} {i : Phase} {e f : List Event} {active : 0 < i.remaining} {b : Cpu}

theorem reset_replay (g : Supply l base top auth a) (h : Cursor l base top a .success s) :
    Path l base top auth s (resetEvents base top) (reset s) := by
  have x := g.ready h.frame h.live
  have pc : s.rip = base + 273#64 := h.pc
  apply Path.wrapper x

  have ok : execute [statusOp] s = reset s := status_effect s x.live
  have data : DataGrants auth [statusOp] s := ⟨⟨[],rfl,by simp⟩,True.intro⟩
  obtain ⟨ev,run⟩ := wrapper_replay_image (Wrapper.status_checked hasADX) pc x.loaded x.code data
    (by rw [ok]; exact x.live)
  have trace : ev = [(s.rip,statusOp,[])] := by rw [replay_observes run];rfl
  rw [ok,trace,pc] at run
  exact profile_wrapper_linked run

#print axioms reset_replay

end Crypto.BlsHashToG2Point.X86_64.Stages
