import Proofs.Secp256k1Sign.MacSeed
import Proofs.Secp256k1Sign.ARMMacGrants

namespace Crypto.Secp256k1.Sign.ARM64
open Crypto.HMACSHA256.ARM64
open Arm64

set_option maxRecDepth 25000
set_option maxHeartbeats 3200000
attribute [local irreducible] EthLib.Cryptography.Hash.Hmac.hmac EthLib.Cryptography.Hash.Hmac.hmac32

structure MacFinished (j : MacIndex) (base : BitVec 64) (s t : State) (c : Mac) : Prop where
  effect : MacStep s.mem t.mem (s.sp) (macKind j)
    (s.readReg64 .x10) (s.readReg64 .x9) c (replacesKey j)
  pc : t.pc = base + BitVec.ofNat 64 (returnOffset j + 24)
  stack : t.sp = s.sp
  live : t.status = .Running
  winner : t.readReg64 .x23 = s.readReg64 .x23
  output : t.readReg64 .x21 = s.readReg64 .x21
  counter : t.readReg64 .x24 = s.readReg64 .x24
  pool : t.readReg64 .x26 = s.readReg64 .x26
  platform : t.readReg64 .x18 = s.readReg64 .x18

theorem mac_finished {fast os base} {j : MacIndex} {s u v o t : State} {c : Mac}
    (set : MacPrepared (macKind j) s u) (call : Entered os (macSite j) base u v)
    (hi : (s.sp).toNat + 424 ≤ 2^64)
    (result : ProfileEntryResult fast v o c.key c.message 200)
    (pc : o.pc = base + BitVec.ofNat 64 (returnOffset j)) (stack : o.sp = s.sp)
    (output : MacOutput (prepareMac (macKind j) s.mem (s.sp) (s.readReg64 .x10) (s.readReg64 .x9))
      o.mem (s.sp) c) (save : TagSaved (replacesKey j) o t) :
    MacFinished j base s t c := by
  constructor
  · refine ⟨hi,o.mem,output,?_⟩
    rw [save.memory,stack]
  · rw [save.pc,pc,BitVec.ofNat_add,← BitVec.add_assoc]
  · exact save.stack.trans stack
  · exact save.live.trans result.live
  · have child : o.readReg64 .x23 = v.readReg64 .x23 := result.saved 6
    exact (save.saved 23 (by decide)).trans (child.trans
      ((call.saved 23 (by decide)).trans (set.saved 23 (by decide))))
  · have child : o.readReg64 .x21 = v.readReg64 .x21 := result.saved 4
    exact (save.saved 21 (by decide)).trans (child.trans
      ((call.saved 21 (by decide)).trans (set.saved 21 (by decide))))
  · have child : o.readReg64 .x24 = v.readReg64 .x24 := result.saved 7
    exact (save.saved 24 (by decide)).trans (child.trans
      ((call.saved 24 (by decide)).trans (set.saved 24 (by decide))))
  · have child : o.readReg64 .x26 = v.readReg64 .x26 := result.saved 9
    exact (save.saved 26 (by decide)).trans (child.trans
      ((call.saved 26 (by decide)).trans (set.saved 26 (by decide))))
  · have child : o.readReg64 .x18 = v.readReg64 .x18 := result.platform.x18
    exact (save.saved 18 (by decide)).trans (child.trans
      ((call.saved 18 (by decide)).trans (set.saved 18 (by decide))))

end Crypto.Secp256k1.Sign.ARM64
