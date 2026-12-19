import Proofs.Secp256k1Sign.RISCVCopyReplay

namespace Crypto.Secp256k1.Sign.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (Replay)

theorem linked_copy_pair {base : BitVec 64}
    {s t : CPU} {b c : Bool} (hs : CopyReady s b) (ht : CopyReady t c)
    (ps : s.pc = base + 0x966#64) (pt : t.pc = base + 0x966#64)
    (stack : s.reg 2 = t.reg 2)
    (ls : BoundCode base s) (lt : BoundCode base t) (vs : CopyAccess s) (vt : CopyAccess t) :
    ∃ events, Replay (program base) s events (copyState s 8) ∧
      Replay (program base) t events (copyState t 8) ∧
      CopyView s (copyState s 8) b 8 ∧ CopyView t (copyState t 8) c 8 := by
  have first := copy_replay hs ls ps vs 8 (by decide)
  have second := copy_replay ht lt pt vt 8 (by decide)
  rw [copy_public hs ht (ps.trans pt.symm) stack] at first
  exact ⟨_,first,second,copy_prefix s b hs 8 (by decide),copy_prefix t c ht 8 (by decide)⟩

end Crypto.Secp256k1.Sign.RISCV64
