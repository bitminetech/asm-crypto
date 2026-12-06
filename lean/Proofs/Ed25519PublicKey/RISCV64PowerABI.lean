import Proofs.Ed25519PublicKey.RISCV64EncodeStack
import Proofs.Ed25519PublicKey.RISCV64CalleeABI

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute_keeps_register reservedStack)

set_option maxRecDepth 8192 in
theorem powerReturned_abi (s : CPU)
    (rounds : ∀ i < 255, PowerRoundGeometry (powerLoop (powerEntered s) i))
    (frame : SavedCallerReturn s (powerCopied s)) : PointCoreABI s (powerReturned s) := by
  have computed : (powerComputed s).reg 2#5 = reservedStack s 64 :=
    (powerLoop_stack (powerEntered s) 255 rounds).trans (powerEntry_stack s)
  have copied : (powerCopied s).reg 2#5 = (powerComputed s).reg 2#5 :=
    execute_keeps_register powerOutputCode (powerComputed s) 2#5 (by decide +kernel)
  exact callReturn_abi s (powerCopied s) 64 (copied.trans computed) frame

end Crypto.Ed25519.PublicKey.RISCV64
