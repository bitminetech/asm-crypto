import Proofs.BlsAggregate.ARMRotationTrace
import Proofs.BlsAggregate.ARMLaunch

set_option maxRecDepth 23000
set_option maxHeartbeats 3500000
namespace Crypto.BlsAggregate.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

theorem gate_path (base : Address) (s : State) (pc : s.pc = base + 200#64)
    (code : (wrapper base).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (imageAt base) s (decodedEvents gate s) (runDecoded gate s) := by
  exact segment (off := 200) (ops := gate) (by decide +kernel) pc code (by rw [branch];exact live)

theorem rotation_path (base : Address) (s : State) (pc : s.pc = base + 220#64)
    (code : (wrapper base).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (imageAt base) s (rotationTrace s) (rotate s) := by
  obtain ⟨_,_,_,_,_,_,_,l,p⟩ := exchange_effect s
  obtain ⟨_,_,_,_,_,_,_,k,_⟩ := iterate_effect (runDecoded exchange s)
  have first := segment (off := 220) (ops := exchange) (by decide +kernel) pc code (l.trans live)
  exact first.append (segment (off := 232) (ops := iterate) (by decide +kernel)
    (by rw [p,pc,BitVec.add_assoc];rfl) (first.keeps_code code) (k.trans (l.trans live)))

#print axioms gate_path
#print axioms rotation_path

end Crypto.BlsAggregate.ARM64
