import Proofs.Secp256k1Verify.RISCVFrame
import Proofs.Secp256k1ECDH.RISCVRejected

namespace Crypto.Secp256k1.Verify.RISCV64
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute)
open Crypto.Secp256k1.PublicKey (valid orderWords)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside stackRegion)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset read8_of_cell)
open Crypto.Baseline (Region)
open Crypto.Kzg.FrFromDigest (digestAt digestValue digest_words_value)
open Crypto.P256.PointLoad (read_limbs_on)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad.ARM64 (Readable Writable)

set_option maxRecDepth 19000
set_option maxHeartbeats 2500000

def framed (s : CPU) := execute saveCode s
def frame (s : CPU) : Region := stackRegion (s.reg 2) 944

structure Initial (base : Addr) (s : CPU) : Prop where
  pc : s.pc = base
  frameRead : Readable s.mem (frame s)
  frameWrite : Writable s.mem (frame s)
  link : s.reg 1 &&& ~~~(1#64) = s.reg 1

theorem framed_outside {base : Addr} {s : CPU} (c : Initial base s)
    (p : Addr) (outside : ¬(frame s).Contains p) : (framed s).mem.cells p = s.mem.cells p := by
  have fit : 832 + 104 ≤ (frame s).bytes := by change 936 ≤ 944; decide
  have good := regionSlice_valid _ _ _ c.frameRead.valid fit
  have away := caller_outside_delta _ good p
    (fun hit => outside (regionSlice_inside _ _ _ c.frameRead.valid fit p hit))
  have loc : (regionSlice (frame s) 832 104).base = s.reg 2 - 112#64 := by
    unfold regionSlice frame stackRegion
    bv_omega
  rw [loc] at away
  rw [framed, (save_effect s).2.2]
  exact writeWords_outside _ _ _ 13 p away

end Crypto.Secp256k1.Verify.RISCV64
