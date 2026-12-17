import Proofs.KzgFk20.X86PadPublic
import Proofs.KzgFk20.PadSpec
import Proofs.BlsG1Mul.X86InfinityTrace

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.X86_64
open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace observes_eq parent_trace_append)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : Cpu} {c : Pad} {i j k off : Nat}

open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority)

theorem pad_replay {base : Val} {a : Authority} {adx : Bool} (h : PadEntry o c) (p : PermittedPad a c)
    (pc : o.rip = base + 176#64) (code : loaded (instructions adx) base o)
    (rights : CodeAuthority (instructions adx) base a) :
    LinkedReplay (mainFamily adx base) a o (parentTrace pad o) (execute pad o) :=
  fragment_replay (fragments adx).padOK pc code rights (pad_allowed h p) (pad_finish h).kept.live

#print axioms pad_replay

end Crypto.Kzg.Fk20.X86_64
