import Proofs.KzgFk20.ARMPadPublic
import Proofs.KzgFk20.PadSpec

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : State} {c : Pad} {i j k off : Nat}

open Crypto.ARM64.Linked (LinkedExecution)

theorem pad_replay {base : Address} (h : PadEntry o c) (p : c.Rights)
    (pc : o.pc = base + 172#64) (loaded : (imageAt base ()).CodeLoaded o.mem)
    (live : o.status = .Running) :
    LinkedExecution (imageAt base) o (decodedEvents pad o) (runDecoded pad o) :=
  segment fragments.padOK pc loaded ((pad_finish h p).kept.r1.trans live)

#print axioms pad_replay

end Crypto.Kzg.Fk20.ARM64
