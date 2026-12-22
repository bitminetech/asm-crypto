import Proofs.Secp256k1Sign.MacSeed
import Proofs.Secp256k1Sign.X86MacPair

namespace Crypto.Secp256k1.Sign.X86_64
open Crypto.HMACSHA256.X86_64
open X86
open Crypto.X86_64 (byteView)

set_option maxRecDepth 25000
set_option maxHeartbeats 3200000
attribute [local irreducible] EthLib.Cryptography.Hash.Hmac.hmac EthLib.Cryptography.Hash.Hmac.hmac32

structure MacFinished (j : MacIndex) (base : BitVec 64) (s t : Cpu) (c : Mac) : Prop where
  effect : MacStep (byteView s.mem) (byteView t.mem) (s.regs.get .rsp) (macKind j)
    (s.regs.get .rbx) (s.regs.get .rdx) c (replacesKey j)
  pc : t.rip = base + BitVec.ofNat 64 (returnOffset j + 43)
  stack : t.regs.get .rsp = s.regs.get .rsp
  live : t.ms = none
  winner : t.regs.get .r12 = s.regs.get .r12
  output : t.regs.get .r14 = s.regs.get .r14
  counter : t.regs.get .r13 = s.regs.get .r13
  pool : t.regs.get .r15 = s.regs.get .r15

theorem mac_finished {fast os base} {j : MacIndex} {s u v o t : Cpu} {c : Mac}
    (set : MacPrepared (macKind j) s u) (call : Entered os (macSite j) base u v)
    (hi : (s.regs.get .rsp).toNat + 424 ≤ 2^64)
    (result : ProfileEntryResult fast v o c.key c.message 200)
    (pc : o.rip = base + BitVec.ofNat 64 (returnOffset j)) (stack : o.regs.get .rsp = s.regs.get .rsp)
    (output : MacOutput (prepareMac (macKind j) (byteView s.mem) (s.regs.get .rsp) (s.regs.get .rbx) (s.regs.get .rdx))
      (byteView o.mem) (s.regs.get .rsp) c) (save : TagSaved (replacesKey j) o t) :
    MacFinished j base s t c := by
  constructor
  · refine ⟨hi,byteView o.mem,output,?_⟩
    rw [save.memory,stack]
  · rw [save.pc,pc,BitVec.ofNat_add,← BitVec.add_assoc]
  · exact save.stack.trans stack
  · exact save.live
  · have child : o.regs.get .r12 = v.regs.get .r12 := result.registers 2
    exact (save.saved .r12 (by decide) (by decide)).trans (child.trans
      ((call.saved .r12 (by decide)).trans (set.saved .r12 (by decide) (by decide) (by decide) (by decide))))
  · have child : o.regs.get .r14 = v.regs.get .r14 := result.registers 4
    exact (save.saved .r14 (by decide) (by decide)).trans (child.trans
      ((call.saved .r14 (by decide)).trans (set.saved .r14 (by decide) (by decide) (by decide) (by decide))))
  · have child : o.regs.get .r13 = v.regs.get .r13 := result.registers 3
    exact (save.saved .r13 (by decide) (by decide)).trans (child.trans
      ((call.saved .r13 (by decide)).trans (set.saved .r13 (by decide) (by decide) (by decide) (by decide))))
  · have child : o.regs.get .r15 = v.regs.get .r15 := result.registers 5
    exact (save.saved .r15 (by decide) (by decide)).trans (child.trans
      ((call.saved .r15 (by decide)).trans (set.saved .r15 (by decide) (by decide) (by decide) (by decide))))

end Crypto.Secp256k1.Sign.X86_64
