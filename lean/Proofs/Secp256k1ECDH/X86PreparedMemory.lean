import Proofs.Secp256k1ECDH.X86ChildReplay
import Proofs.P256PointLoad.WordMemory

namespace Crypto.Secp256k1.ECDH.X86_64

open Crypto.Secp256k1.PublicKey (orderWords valid)

open X86
open Crypto.Baseline (Authority Region)
open Crypto.X86_64 (byteView byteView_read byteView_write64)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs)
open Crypto.Secp256k1.PointAdd.X86_64 (destination source copied_word)
open Crypto.P256.PointLoad (read_limbs_on read_written_limbs)
open Crypto.P256.PointLoad.X86_64 (limbs)

set_option maxRecDepth 23000
set_option maxHeartbeats 2200000

def local32 (s : Cpu) (off : Nat) : Region := regionSlice (frame s) (920 + off) 32

private theorem stage_write_outside (m : Arm64.Memory) (r : Region) (valid : r.Valid)
    (words : Nat → Val) (n : Nat) (fits : 8 * n ≤ r.bytes) (p : Val) (outside : ¬r.Contains p) :
    (Crypto.HMACSHA256.ARM64.writeWords m r.base words n).cells p = m.cells p :=
  writeWords_outside _ _ _ _ _ (fits.trans (caller_outside_delta r valid p outside))

attribute [local irreducible] tested mulPrepared

private theorem scalar_place {s : Cpu} [Prefix s] (b : (tested s).regs.get .rsp = s.regs.get .rsp - 344#64) :
    (tested s).regs.get .rsp = (local32 s 0).base := by
  have addr := local_address b 0
  simpa only [local32, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using addr

theorem setup_memory_frames {base : Val} {a : Authority} {s : Cpu} [Prefix s] (c : Entry base a s)
    (yes : valid (inputValue s) = true) :
    ∀ p, ¬(local32 s 0).Contains p → (byteView (mulPrepared s).mem).cells p = (byteView (tested s).mem).cells p := by
  have prep := prepare_mul c yes
  intro p outside
  rw [prep.scalar.memory,scalar_place prep.scalarSP]
  exact stage_write_outside _ (local32 s 0) (regionSlice_valid _ _ _ c.stackRead.valid
    (by change 952 ≤ 1264; decide)) _ 4 (by change 32 ≤ 32; decide) p outside

theorem scalar_written {base : Val} {a : Authority} {s : Cpu} [Prefix s] (c : Entry base a s)
    (yes : valid (inputValue s) = true) :
    readLimbs (byteView (mulPrepared s).mem) (local32 s 0).base = limbs (tested s) := by
  have prep := prepare_mul c yes
  rw [prep.scalar.memory, scalar_place prep.scalarSP]
  change readLimbs (writeLimbs _ (local32 s 0).base _) (local32 s 0).base = _
  exact read_written_limbs _ _ _

theorem setup_outside {base : Val} {a : Authority} {s : Cpu} [Prefix s] (c : Entry base a s)
    (yes : valid (inputValue s) = true) (p : Val) (outside : ¬(frame s).Contains p) :
    (byteView (mulPrepared s).mem).cells p = (byteView (tested s).mem).cells p := by
  exact setup_memory_frames c yes p (fun hit => outside
    (regionSlice_inside _ 920 32 c.stackRead.valid (by change 952 ≤ 1264; decide) p hit))

end Crypto.Secp256k1.ECDH.X86_64
