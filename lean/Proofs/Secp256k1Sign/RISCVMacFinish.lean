import Proofs.Secp256k1Sign.MacSeed
import Proofs.Secp256k1Sign.RISCVMacPair

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.HMACSHA256.RISCV64
open Crypto.RISCV64 (CPU)

set_option maxRecDepth 25000
set_option maxHeartbeats 3200000
attribute [local irreducible] EthLib.Cryptography.Hash.Hmac.hmac EthLib.Cryptography.Hash.Hmac.hmac32

structure MacFinished (j : MacIndex) (base : BitVec 64) (s t : CPU) (c : Mac) : Prop where
  effect : MacStep s.mem t.mem (s.reg 2) (macKind j)
    (s.reg 6) (s.reg 5) c (replacesKey j)
  pc : t.pc = base + BitVec.ofNat 64 (returnOffset j + 16)
  stack : t.reg 2 = s.reg 2
  winner : t.reg 20 = s.reg 20
  output : t.reg 19 = s.reg 19
  counter : t.reg 21 = s.reg 21
  pool : t.reg 25 = s.reg 25

theorem mac_finished {base} {j : MacIndex} {s u v o t : CPU} {c : Mac}
    (set : MacPrepared (macKind j) s u) (call : Entered (macSite j) base u v)
    (hi : (s.reg 2).toNat + 424 ≤ 2^64)
    (result : EntryResult v o 200 (Crypto.Reference.hmacSha256 c.key c.message 200))
    (pc : o.pc = base + BitVec.ofNat 64 (returnOffset j)) (stack : o.reg 2 = s.reg 2)
    (output : MacOutput (prepareMac (macKind j) s.mem (s.reg 2) (s.reg 6) (s.reg 5))
      o.mem (s.reg 2) c) (save : TagSaved (replacesKey j) o t) :
    MacFinished j base s t c := by
  constructor
  · refine ⟨hi,o.mem,output,?_⟩
    rw [save.memory,stack]
  · rw [save.pc,pc,BitVec.ofNat_add,← BitVec.add_assoc]
  · exact save.stack.trans stack
  · have child : o.reg 20 = v.reg 20 := result.2.2.2.1 5
    exact (save.saved 20 (by decide)).trans (child.trans
      ((call.saved 20 (by decide)).trans (set.saved 20 (by decide) (by decide))))
  · have child : o.reg 19 = v.reg 19 := result.2.2.2.1 4
    exact (save.saved 19 (by decide)).trans (child.trans
      ((call.saved 19 (by decide)).trans (set.saved 19 (by decide) (by decide))))
  · have child : o.reg 21 = v.reg 21 := result.2.2.2.1 6
    exact (save.saved 21 (by decide)).trans (child.trans
      ((call.saved 21 (by decide)).trans (set.saved 21 (by decide) (by decide))))
  · have child : o.reg 25 = v.reg 25 := result.2.2.2.1 10
    exact (save.saved 25 (by decide)).trans (child.trans
      ((call.saved 25 (by decide)).trans (set.saved 25 (by decide) (by decide))))

end Crypto.Secp256k1.Sign.RISCV64
