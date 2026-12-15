import Proofs.BlsAggregateKeys.RISCVLaunchTrace
import Proofs.BlsAggregateKeys.RISCVIterate

namespace Crypto.BlsAggregateKeys.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (Replay Loaded fragment_replay)
open Crypto.X25519.Invert.RISCV64 (observations execute)

theorem gate_path (entry s : CPU) (code : Loaded (imagesAt entry) s.mem) (exec : Executable entry s)
    (pc : s.pc = entry.pc + 142#64) :
    Replay (imagesAt entry) s (observations gate s) (execute gate s) :=
  fragment_replay (fragments entry).2.2.2.2.2.2.2.2.2.1 pc code exec (by rw [gate_bytes];exact ⟨rfl,trivial⟩)

theorem iterate_path (entry s : CPU) (code : Loaded (imagesAt entry) s.mem) (exec : Executable entry s)
    (pc : s.pc = entry.pc + 172#64) :
    Replay (imagesAt entry) s (observations iterate s) (execute iterate s) :=
  fragment_replay (fragments entry).2.2.2.2.2.2.2.2.2.2.2.2.2.1 pc code exec
    (by rw [iterate_bytes];exact ⟨rfl,rfl,rfl,trivial⟩)

theorem empty_path (entry s : CPU) (code : Loaded (imagesAt entry) s.mem) (exec : Executable entry s)
    (pc : s.pc = entry.pc + 238#64) :
    Replay (imagesAt entry) s (observations emptyList s) (execute emptyList s) :=
  fragment_replay (fragments entry).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 pc code exec (empty_grants s)

end Crypto.BlsAggregateKeys.RISCV64
