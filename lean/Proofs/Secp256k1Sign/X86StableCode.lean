import Proofs.Secp256k1Sign.Stable
import Proofs.Secp256k1Sign.X86PointEntry
import Proofs.Secp256k1Sign.X86PointValues

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64 (byteView)

theorem stable_code {sp depth a bytes base} {s t : Cpu}
    (h : Stable (byteView s.mem) (byteView t.mem) sp depth)
    (w : AuthorityWindow a sp depth)
    (rights : Crypto.X86_64.Linked.CodeAuthority bytes base a)
    (start : Crypto.X86_64.FieldReplay.loaded bytes base s) :
    Crypto.X86_64.FieldReplay.loaded bytes base t := by
  have away : ClearRange sp depth base (byteLength bytes) :=
    fun i hi hp => rights.separate _ (rights.code i hi).2 (w.output _ hp).2
  intro i hi
  exact (congrArg UInt8.ofBitVec (h.read8 away i hi)).trans (start i hi)

end Crypto.Secp256k1.Sign.X86_64
