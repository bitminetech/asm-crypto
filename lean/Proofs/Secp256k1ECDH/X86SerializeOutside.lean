import Proofs.Secp256k1ECDH.X86SerializePhases

namespace Crypto.Secp256k1.ECDH.X86_64
open Crypto.Secp256k1.PublicKey (valid generator encode)

open X86
open Crypto.Baseline (Region)
open Crypto.X86_64 (byteView)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)

set_option maxRecDepth 23000
set_option maxHeartbeats 3000000

/-- Coordinate output preserves memory outside its 32-byte destination. -/
theorem coordinate_memory_outside (s : Cpu) (off : Nat) (p : Val)
    (valid : (⟨s.regs.get .rbp + BitVec.ofNat 64 off, 32⟩ : Region).Valid)
    (outside : ¬(⟨s.regs.get .rbp + BitVec.ofNat 64 off, 32⟩ : Region).Contains p) :
    (coordinateMemory s off).read p = s.mem.read p := by
  have distance := caller_outside_delta _ valid p outside
  have same := writeWords_outside (byteView s.mem) (s.regs.get .rbp + BitVec.ofNat 64 off)
    (Crypto.Secp256k1.PublicKey.ARM64.outputWord (Crypto.P256.PointLoad.X86_64.limbs s)) 4 p distance
  rw [← coordinate_memory_view] at same
  simp only [byteView, Arm64.Memory.ofFn] at same
  simpa using same

end Crypto.Secp256k1.ECDH.X86_64
