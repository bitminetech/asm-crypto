import Proofs.Ed25519PublicKey.X86LinkedReplay
import Proofs.Ed25519PublicKey.CallerGeometry

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)

def publicKeyScope (windows : Bool) (base : Val) (s : Cpu) : BorrowScope :=
  callScope (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi)

end Crypto.Ed25519.PublicKey.X86_64
