import Proofs.X25519.ARM64FinalCalls
import Proofs.X25519.ARM64NestedAccess

namespace Crypto.X25519.Ladder.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (checkStraightLine_permitted)

theorem SwapPairAt.keeps_code {base : BitVec 64} {i j : Fin 24} {s out : Arm64.State}
    {swap : Bool} (run : SwapPairAt base i j swap s out) {p : Arm64.Program}
    (code : p.CodeLoaded s.mem) : p.CodeLoaded out.mem := by
  obtain ⟨_, first, second⟩ := run.swaps
  exact second.image_kept (first.image_kept code)

theorem SwapPairAt.keeps_read {base : BitVec 64} {i j : Fin 24} {s out : Arm64.State}
    {swap : Bool} (run : SwapPairAt base i j swap s out)
    (p : BitVec 64) (n : Nat) (read : s.mem.canRead p n = true) :
    out.mem.canRead p n = true := by
  obtain ⟨_, first, second⟩ := run.swaps
  exact second.keeps_read p n (first.keeps_read p n read)

theorem SwapPairAt.keeps_write {base : BitVec 64} {i j : Fin 24} {s out : Arm64.State}
    {swap : Bool} (run : SwapPairAt base i j swap s out) (p : BitVec 64) (n : Nat) :
    out.mem.canWrite p n = s.mem.canWrite p n := by
  obtain ⟨_, first, second⟩ := run.swaps
  exact (second.keeps_write p n).trans (first.keeps_write p n)

end Crypto.X25519.Ladder.ARM64
