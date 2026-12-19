import Proofs.Secp256k1Sign.RISCVControlCode

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay fragment_replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (Op observations observations_append DataGrants dataGrants_append)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps

set_option maxRecDepth 24000
set_option maxHeartbeats 3800000

private theorem seedControl_data (s : CPU) : DataGrants seedControl s :=
  ⟨rfl,rfl,rfl,rfl,trivial⟩

theorem seedControl_replay {base s} (pc : s.pc = base + 0x586#64)
    (code : Loaded (program base) s.mem)
    (exec : CodeGrants SignImage.RISCV64.instructions base s) :
    Replay (program base) s (observations seedControl s) (runOps seedControl s) := by
  exact fragment_replay (seedControl_checked base) pc code exec (seedControl_data s)

private theorem countControl_data (s : CPU) : DataGrants countControl s :=
  ⟨rfl,rfl,trivial⟩

theorem countControl_replay {base s} (pc : s.pc = base + 0x5e6#64)
    (code : Loaded (program base) s.mem)
    (exec : CodeGrants SignImage.RISCV64.instructions base s) :
    Replay (program base) s (observations countControl s) (runOps countControl s) := by
  exact fragment_replay (countControl_checked base) pc code exec (countControl_data s)

private theorem retryControl_data (s : CPU) : DataGrants retryControl s :=
  ⟨rfl,rfl,rfl,trivial⟩

theorem retryControl_replay {base s} (pc : s.pc = base + 0x984#64)
    (code : Loaded (program base) s.mem)
    (exec : CodeGrants SignImage.RISCV64.instructions base s) :
    Replay (program base) s (observations retryControl s) (runOps retryControl s) := by
  exact fragment_replay (retryControl_checked base) pc code exec (retryControl_data s)

private theorem testSeed_data (s : CPU) : DataGrants testSeed s :=
  ⟨rfl,rfl,trivial⟩

theorem testSeed_replay {base s} (pc : s.pc = base + 0x5ee#64)
    (code : Loaded (program base) s.mem)
    (exec : CodeGrants SignImage.RISCV64.instructions base s) :
    Replay (program base) s (observations testSeed s) (runOps testSeed s) := by
  exact fragment_replay (testSeed_checked base) pc code exec (testSeed_data s)

private theorem testFirst_data (s : CPU) : DataGrants testFirst s :=
  ⟨rfl,trivial⟩

theorem testFirst_replay {base s} (pc : s.pc = base + 0x5f6#64)
    (code : Loaded (program base) s.mem)
    (exec : CodeGrants SignImage.RISCV64.instructions base s) :
    Replay (program base) s (observations testFirst s) (runOps testFirst s) := by
  exact fragment_replay (testFirst_checked base) pc code exec (testFirst_data s)

private theorem secondSeed_data (s : CPU) : DataGrants secondSeed s :=
  ⟨rfl,rfl,rfl,trivial⟩

theorem secondSeed_replay {base s} (pc : s.pc = base + 0x5fa#64)
    (code : Loaded (program base) s.mem)
    (exec : CodeGrants SignImage.RISCV64.instructions base s) :
    Replay (program base) s (observations secondSeed s) (runOps secondSeed s) := by
  exact fragment_replay (secondSeed_checked base) pc code exec (secondSeed_data s)

end Crypto.Secp256k1.Sign.RISCV64
