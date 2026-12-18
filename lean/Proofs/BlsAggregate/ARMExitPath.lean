import Proofs.BlsAggregate.ARMExit
import Proofs.BlsAggregate.ARMLaunch

set_option maxRecDepth 23000
set_option maxHeartbeats 3500000
namespace Crypto.BlsAggregate.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

theorem empty_path (base : Address) (s : State) (pc : s.pc = base + 264#64)
    (code : (wrapper base).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (imageAt base) s (decodedEvents emptyList s) (runDecoded emptyList s) := by
  obtain ⟨_,_,_,l,_⟩ := empty_effect s
  exact segment (off := 264) (ops := emptyList) (by decide +kernel) pc code (l.trans live)

theorem invalid_path (base : Address) (s : State) (pc : s.pc = base + 272#64)
    (code : (wrapper base).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (imageAt base) s (decodedEvents invalidSignature s) (runDecoded invalidSignature s) := by
  obtain ⟨_,_,_,l,_⟩ := invalid_effect s
  exact segment (off := 272) (ops := invalidSignature) (by decide +kernel) pc code (l.trans live)

theorem success_path (base : Address) (s : State) (pc : s.pc = base + 256#64)
    (code : (wrapper base).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (imageAt base) s (decodedEvents success s) (runDecoded success s) := by
  obtain ⟨_,_,_,l,_⟩ := success_effect s
  exact segment (off := 256) (ops := success) (by decide +kernel) pc code (l.trans live)

#print axioms empty_path
#print axioms invalid_path
#print axioms success_path

end Crypto.BlsAggregate.ARM64
