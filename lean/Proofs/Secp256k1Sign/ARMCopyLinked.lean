import Proofs.Secp256k1Sign.ARMCopyReplay

namespace Crypto.Secp256k1.Sign.ARM64

open Arm64
open Crypto.ARM64.Linked (LinkedExecution)

theorem linked_copy_pair {os : SignImage.ARM64.System} {base : BitVec 64}
    {s t : State} {b c : Bool} (hs : CopyReady s b) (ht : CopyReady t c)
    (ps : s.pc = base + 0x4d0#64) (pt : t.pc = base + 0x4d0#64)
    (stack : s.sp = t.sp)
    (ls : (program os base ()).CodeLoaded s.mem) (lt : (program os base ()).CodeLoaded t.mem)
    (vs : s.status = .Running) (vt : t.status = .Running) :
    ∃ events, LinkedExecution (program os base) s events (copyState s 8) ∧
      LinkedExecution (program os base) t events (copyState t 8) ∧
      CopyView s (copyState s 8) b 8 ∧ CopyView t (copyState t 8) c 8 := by
  have first := copy_replay os hs ls ps vs 8 (by decide)
  have second := copy_replay os ht lt pt vt 8 (by decide)
  rw [copy_public hs ht (ps.trans pt.symm) stack] at first
  exact ⟨_,first,second,copy_prefix s b hs 8 (by decide),copy_prefix t c ht 8 (by decide)⟩

end Crypto.Secp256k1.Sign.ARM64
