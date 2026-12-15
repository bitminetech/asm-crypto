import Proofs.Secp256k1ECDH.X86PreparedMemory
import Proofs.Secp256k1PointAffine.Arithmetic
import Proofs.P256PointLoad.X86Arithmetic

namespace Crypto.Secp256k1.ECDH.X86_64

open Crypto.Secp256k1.PublicKey (orderWords valid)

open X86
open Crypto.Baseline (Authority Region)
open Crypto.X86_64 (byteView)
open Crypto.Secp256k1.PointAdd.X86_64 (CopyLayout Copied source destination copied_word)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad (read_limbs_on)
open Crypto.P256.PointLoad.X86_64 (limbs view_cells)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)

set_option maxRecDepth 23000
set_option maxHeartbeats 2600000

structure TableValues (base : Val) (s : Cpu) : Prop where
  prime : (readLimbs (byteView s.mem) (constants base).base).value = PointAdd.prime
  inverse : (s.mem.readSize .q ((constants base).base + 32#64)).toNat = 0xd838091dd2253531
  unit : (readLimbs (byteView s.mem) ((constants base).base + 40#64)).value = PublicKey.generator.z.raw.val
  coefficient : (readLimbs (byteView s.mem) ((constants base).base + 272#64)).value = PointAdd.coefficient.raw.val
  exponent : (readLimbs (byteView s.mem) ((constants base).base + 336#64)).value = PointAffine.exponent

theorem staging_values {base : Val} {a : Authority} {s : Cpu} [Prefix s] (c : Entry base a s)
    (yes : valid (inputValue s) = true) :
    readLimbs (byteView (mulPrepared s).mem) (local32 s 0).base = limbs (tested s) ∧
    readLimbs (byteView (mulPrepared s).mem) (local32 s 32).base =
      readLimbs (byteView (entered s).mem) (local32 s 32).base ∧
    readLimbs (byteView (mulPrepared s).mem) (local32 s 64).base =
      readLimbs (byteView (entered s).mem) (local32 s 64).base ∧
    readLimbs (byteView (mulPrepared s).mem) (local32 s 96).base =
      readLimbs (byteView (entered s).mem) (local32 s 96).base := by
  have same (off : Nat) (fits : 920 + off + 32 ≤ 1264) (above : 32 ≤ off) :
      readLimbs (byteView (mulPrepared s).mem) (local32 s off).base =
        readLimbs (byteView (entered s).mem) (local32 s off).base := by
    have dis := regionSlices_disjoint (frame s) 920 32 (920 + off) 32 c.stackRead.valid (by omega) fits
    have held p (hit : (local32 s off).Contains p) :
        (byteView (mulPrepared s).mem).cells p = (byteView (entered s).mem).cells p := by
      rw [← (native_gate c).memory]
      exact setup_memory_frames c yes p (fun near => dis p ⟨near,hit⟩)
    have good : (local32 s off).Valid := regionSlice_valid _ _ _ c.stackRead.valid fits
    have eq := read_limbs_on good held 0 (by change 32 ≤ 32; decide)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using eq
  exact ⟨scalar_written c yes,same 32 (by decide) (by decide),same 64 (by decide) (by decide),
    same 96 (by decide) (by decide)⟩

end Crypto.Secp256k1.ECDH.X86_64
