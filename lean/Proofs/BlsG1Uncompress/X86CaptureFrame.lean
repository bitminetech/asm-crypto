import Proofs.BlsG1Uncompress.X86CaptureReplay
import Proofs.BlsG1Uncompress.X86InfinityScan

namespace Crypto.BlsG1Uncompress.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase frame_saved_outside frame_saved_memory pushedMemory)
open Crypto.X86_64 (byteView byteView_read)

/-- Bytes outside the saved-register area survive entry's six stack writes. -/
theorem capture_frame_byte (s : Cpu) (live : s.ms = none) (p : Val)
    (outside : 48 ≤ (p - savedBase s).toNat) : (execute capture s).mem.read p = s.mem.read p := by
  rw [(capture_effect s live).memory, ← frame_saved_memory .key s]
  exact frame_saved_outside .key s p outside

theorem capture_input_bytes (s : Cpu) (live : s.ms = none) (p : Val)
    (outside : ∀ j < 48, 48 ≤ (p + BitVec.ofNat 64 j - savedBase s).toNat) :
    Crypto.BlsG1Uncompress.ARM64.readMemoryBytes (byteView (execute capture s).mem) p =
      Crypto.BlsG1Uncompress.ARM64.readMemoryBytes (byteView s.mem) p := by
  apply Vector.ext
  intro i hi
  simp only [Crypto.BlsG1Uncompress.ARM64.readMemoryBytes, Vector.getElem_ofFn, byteView_read]
  rw [capture_frame_byte s live _ (outside i hi)]

theorem capture_read_size (s : Cpu) (live : s.ms = none) (p : Val) (n : Nat)
    (outside : ∀ j < n, 48 ≤ (p + BitVec.ofNat 64 j - savedBase s).toNat) :
    (execute capture s).mem.readN p n = s.mem.readN p n := by
  apply Mem.readN_congr _ _ _ n
  intro j hj
  exact capture_frame_byte s live _ (outside j hj)

end Crypto.BlsG1Uncompress.X86_64
