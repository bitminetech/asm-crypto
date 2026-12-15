import Proofs.Secp256k1ECDH.RISCVPreparedMemory
import Proofs.Secp256k1PointAdd.RISCVInvoke

namespace Crypto.Secp256k1.ECDH.RISCV64

open Crypto.Secp256k1.PublicKey (orderWords valid)

open Crypto.RISCV64 (Addr CPU)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (writeWords_word)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PointAdd.RISCV64 (source destination Copied CopyLayout pointAt residues)
open Crypto.P256.PointLoad (read_limbs_on)

set_option maxRecDepth 17000
set_option maxHeartbeats 650000

theorem prepared_peer {base : Addr} {s : CPU} [Prefix s] (c : Invocation base s) :
    pointAt (mulPrepared s) ((frame s).base + 1024#64) = residues (peerPoint s) := by
  have fit : 1024 + 96 ≤ (frame s).bytes := by change 1120 ≤ 1392; decide
  have dis := regionSlices_disjoint (frame s) 992 32 1024 96 c.memoryRead.valid (by decide) fit
  have kept (p : Addr) (yes : (regionSlice (frame s) 1024 96).Contains p) :
      (mulPrepared s).mem.cells p = (entered s).mem.cells p :=
    setup_memory c p (fun near => dis p ⟨near,yes⟩)
  have eq (off : Nat) (bound : off + 32 ≤ 96) :=
    read_limbs_on (regionSlice_valid _ _ _ c.memoryRead.valid fit) kept off bound
  have x := eq 0 (by decide)
  have y := eq 32 (by decide)
  have z := eq 64 (by decide)
  simp only [regionSlice,BitVec.ofNat_eq_ofNat,BitVec.add_zero] at x y z
  rw [← c.point]
  unfold pointAt
  change readLimbs _ _ = _ at x
  simp only [readLimbs] at x y z
  unfold Crypto.P256.ModAdd.RISCV64.readLimbs
  rw [x,y,z]

end Crypto.Secp256k1.ECDH.RISCV64
