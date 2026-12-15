import Proofs.BlsAggregateKeys.ARMPrepare

namespace Crypto.BlsAggregateKeys.ARM64
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Baseline (Address)

theorem init_path (base : Address) (s : State)
    (code : (wrapper base).CodeLoaded s.mem) (pc : s.pc = base + 48#64)
    (live : (prepared s).status = .Running) :
    LinkedExecution (imageAt base) s (decodedEvents setup s) (prepared s) := by
  rw [← prepared_code] at live ⊢
  exact segment fragments.2.1 pc code live

end Crypto.BlsAggregateKeys.ARM64
