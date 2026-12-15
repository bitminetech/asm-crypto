import Proofs.BlsAggregateKeys.RISCVPrologue
import Proofs.BlsAggregateKeys.RISCVPreparePath
namespace Crypto.BlsAggregateKeys.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.RISCV64.Linked (Replay Loaded fragment_replay)

theorem capture_path (entry s : CPU) (pc : s.pc = entry.pc)
    (loaded : Loaded (imagesAt entry) s.mem) (exec : Executable entry s)
    (canWrite : ∀ j : Fin 13,
    (Access.write (s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * j.val)) .double).permitted s.mem = true)
    (lo : (Access.read (listBase s + 8#64) .double).permitted (saved s).mem = true)
    (hi : (Access.read (listBase s + 16#64) .double).permitted (saved s).mem = true) :
    Replay (imagesAt entry) s (observations capture s) (afterCapture s) :=
  fragment_replay (fragments entry).1 (by simpa [imagesAt] using pc) loaded exec
    (capture_grants s canWrite lo hi)

end Crypto.BlsAggregateKeys.RISCV64
