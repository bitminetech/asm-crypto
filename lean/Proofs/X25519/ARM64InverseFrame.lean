import Proofs.X25519.ARM64FinalCalls
import Proofs.X25519.ARM64Readable

namespace Crypto.X25519.Ladder.ARM64

theorem InvokedInverse.ready {base : BitVec 64} {s out : Arm64.State}
    (run : InvokedInverse base s out) (ready : WorkReady base s) : WorkReady base out := by
  obtain ⟨prepared, _, prep, _, body⟩ := run.path
  have actual := replay_state prep
  subst prepared
  change Invert.ARM64.LinkedReplay (invertBase base) (swapPrepared invertSite s) _ out at body
  have mem := swapPrepared_memory invertSite s
  have keeps {p : Arm64.Program} (loaded : p.CodeLoaded s.mem) : p.CodeLoaded out.mem :=
    body.keeps_code (mem.symm ▸ loaded)
  have canWrite (p : BitVec 64) (n : Nat) : out.mem.canWrite p n = s.mem.canWrite p n := by
    rw [body.canWrite_eq, mem]
  have canRead (p : BitVec 64) (n : Nat) (valid : s.mem.canRead p n = true) :
      out.mem.canRead p n = true :=
    inversion_readable body p n (mem.symm ▸ valid)
  refine ⟨keeps ready.top, fun job => keeps (ready.bodies job), ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, run.live⟩
  · intro slot index
    rw [run.sp]
    exact canRead _ _ (ready.slots.reads slot index)
  · intro slot index
    rw [run.sp, canWrite]
    exact ready.slots.writes slot index
  · unfold Arm64.State.spAligned
    rw [run.sp]
    exact ready.aligned
  · intro index
    rw [Crypto.X25519.Mul.Standard.ARM64.scratch, run.sp]
    exact canRead _ _ (ready.stack.1 index)
  · intro index
    rw [Crypto.X25519.Mul.Standard.ARM64.scratch, run.sp, canWrite]
    exact ready.stack.2 index

end Crypto.X25519.Ladder.ARM64
