import Proofs.BlsHashToG2Point.X86Arrival
import Proofs.BlsHashToG2Point.Footprint

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.X86_64.Stages

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsXmd.ARM64 (Same)

variable {l : Layout} {fast : Bool} {base : Val} {s t : Cpu} {site : CallSite} {top : Val}
  {m : Arm64.Memory} {i : Phase}

theorem byte_retained (m n : Mem) : Retained (byteView m) (byteView n) := by
  refine ⟨rfl,fun p k read => ?_⟩
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    have h := ih (p+1#64)
    simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
      Bool.and_eq_true] at h read ⊢
    have next := h ⟨read.1.2,read.2.2⟩
    exact ⟨⟨read.1.1,next.1⟩,read.2.1,next.2⟩

theorem Entered.outside (e : Entered fast base site s t) (room : Room l top 2752)
    (stack : s.regs.get .rsp = top) (p : Val) (away : ¬(stackRegion top 2752).Contains p) :
    (byteView t.mem).cells p = (byteView s.mem).cells p := by
  rw [e.memory, Crypto.X86_64.byteView_write64,stack]
  apply Crypto.ARM64.Imported.write64_cells_outside
  exact Crypto.ARM64.Imported.caller_outside_delta _ (room.narrow (by decide : 8 ≤ 2752)).stack p
    (fun hit => away (room.sub (by decide : 8 ≤ 2752) hit))

theorem Entered.advance (e : Entered fast base site s t) (room : Room l top 2752)
    (stack : s.regs.get .rsp = top) (active : 0 < i.remaining)
    (f : Footprint l top 2752 m (byteView s.mem) i) (d : i.Data l (byteView s.mem)) :
    Footprint l top 2752 m (byteView t.mem) i ∧ i.Data l (byteView t.mem) := by
  have away := e.outside room stack
  exact ⟨f.push (byte_retained _ _) away,d.preserve room.valid active
    (fun p hit => away p (fun under => room.work p ⟨under,hit⟩))⟩

#print axioms byte_retained
#print axioms Entered.outside
#print axioms Entered.advance

end Crypto.BlsHashToG2Point.X86_64.Stages
