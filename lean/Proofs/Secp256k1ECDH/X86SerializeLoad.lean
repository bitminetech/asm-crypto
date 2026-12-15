import Proofs.Secp256k1ECDH.X86SerializeCode
import Proofs.Poly1305.X86MacFragments

namespace Crypto.Secp256k1.ECDH.X86_64
open Crypto.Secp256k1.PublicKey (valid generator encode)

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (load_word_effect)
open Crypto.P256.PointLoad.X86_64 (limbs)
open Crypto.P256.ModMul.X86_64 (readLimbs)

set_option maxRecDepth 23000
set_option maxHeartbeats 3000000

structure CoordinateLoaded (off : Nat) (s t : Cpu) : Prop where
  words : limbs t = readLimbs s.mem (s.regs.get .rsp + BitVec.ofNat 64 off)
  memory : t.mem = s.mem
  stack : t.regs.get .rsp = s.regs.get .rsp
  output : t.regs.get .rbp = s.regs.get .rbp
  pc : t.rip = s.rip + 32#64
  live : t.ms = s.ms

theorem coordinate_loaded (s : Cpu) (off : Nat) (live : s.ms = none) :
    CoordinateLoaded off s (execute (coordinateSource off) s) := by
  simp only [coordinateSource, execute, List.foldl_cons, List.foldl_nil, load_word_effect, live]
  constructor <;> simp (config := {decide := true}) [limbs, readLimbs, Regs.get_set_ne,
    Regs.get_set_same, BitVec.ofNat_add, BitVec.add_assoc, live]

end Crypto.Secp256k1.ECDH.X86_64
