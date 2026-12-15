import Proofs.Secp256k1ECDH.X86SuccessReturn

namespace Crypto.Secp256k1.ECDH.X86_64
open Crypto.Secp256k1.PublicKey (valid generator encode)

open X86
open Crypto.Baseline (Authority Region)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.P256.PointLoad.X86_64 (limbs)
open Crypto.Secp256k1.PointAffine.X86_64 (read_limbs_agree)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)

set_option maxRecDepth 23000
set_option maxHeartbeats 4000000

/-- The serializer loads the original affine x-coordinate; output writes cannot alias the frame. -/
theorem serializer_input_values {base : Val} {a : Authority} {s t : Cpu} [Prefix s] (c : Entry base a s)
    (live : t.ms = none) (ptr : t.regs.get .rbp = s.regs.get .rdx)
    (stack : t.regs.get .rsp = s.regs.get .rsp - 344#64) :
    (limbs (loadedX t)).value = (readLimbs t.mem (t.regs.get .rsp + 224#64)).value := by
  have tag := tag_effect t live
  have tagLive : (tagged t).ms = none := tag.live
  have tagStack : (tagged t).regs.get .rsp = t.regs.get .rsp := tag.stack
  have tagPtr : (tagged t).regs.get .rbp = s.regs.get .rdx := tag.pointer.trans ptr
  have xLoad := coordinate_loaded (tagged t) 224 tagLive
  have xLive : (loadedX t).ms = none := xLoad.live.trans tagLive
  have xPtr : (loadedX t).regs.get .rbp = s.regs.get .rdx := xLoad.output.trans tagPtr
  have tagAway (p : Val) (f : (frame s).Contains p) : p ≠ t.regs.get .rbp := by
    intro eq
    have atOutput : (output s).Contains p := by
      rw [eq, ptr]
      simpa [output] using Crypto.ARM64.Imported.caller_region_contains_offset (output s) c.outputWrite.valid 0 (by change 0 < 33; decide)
    exact c.frameOutput p ⟨f, atOutput⟩
  have sameTag (p : Val) (f : (frame s).Contains p) : (tagged t).mem.read p = t.mem.read p := by
    rw [tag.memory]
    exact Mem.read_write_ne _ _ _ _ (tagAway p f)
  have xWords := read_limbs_agree c.stackRead.valid sameTag 1144 (by change 1176 ≤ 1264; decide)
  have xAddr : (frame s).base + BitVec.ofNat 64 1144 = t.regs.get .rsp + 224#64 := by
    rw [stack]; change s.regs.get .rsp - 1264#64 + 1144#64 = _; bv_omega
  rw [xAddr] at xWords
  have x : limbs (loadedX t) = readLimbs (tagged t).mem ((tagged t).regs.get .rsp + 224#64) := xLoad.words
  rw [tagStack, xWords] at x
  exact congrArg _ x

end Crypto.Secp256k1.ECDH.X86_64
