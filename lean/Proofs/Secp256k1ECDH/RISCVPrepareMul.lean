import Proofs.Secp256k1ECDH.RISCVRejected

namespace Crypto.Secp256k1.ECDH.RISCV64

open Crypto.Secp256k1.PublicKey (orderWords valid)

open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (execute)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid disjoint_subsets)
open Crypto.Secp256k1.PointAdd.RISCV64 (source destination copies Copied)
open Crypto.Secp256k1.PointMul.RISCV64 (liftPoly)
open Crypto.HMACSHA256.ARM64 (writeWords)

set_option maxRecDepth 17500
set_option maxHeartbeats 550000

def mulPrepared (s : CPU) [Prefix s] := execute storeScalar (tested s)
theorem prepared_from_setup (s : CPU) [Prefix s] : execute setupMul (tested s) = mulPrepared s := rfl

theorem accepted_pc {base : Addr} {s : CPU} [Prefix s] (c : Invocation base s) (accept : valid (inputValue s) = true) :
    (tested s).pc = base + 442#64 := by
  rw [(native_gate c).pc, original_key c, accept, (enter_native c).pc, c.pc, BitVec.add_assoc]
  rfl

theorem prepared_pc {base : Addr} {s : CPU} [Prefix s] (c : Invocation base s)
    (yes : valid (inputValue s) = true) : (mulPrepared s).pc = base + 450#64 := by
  rw [mulPrepared,(scalar_stored (tested s)).pc,accepted_pc c yes, BitVec.add_assoc]
  rfl

theorem prepared_stack {base : Addr} {s : CPU} [Prefix s] (c : Invocation base s)
    (_accept : valid (inputValue s) = true) :
    (mulPrepared s).reg 2#5 = s.reg 2#5 - 400#64 := by
  change (mulPrepared s).regs[2] = _
  rw [show (mulPrepared s).regs = (tested s).regs from (scalar_stored (tested s)).regs]
  exact (native_gate c).stack.trans (enter_native c).sp

end Crypto.Secp256k1.ECDH.RISCV64
