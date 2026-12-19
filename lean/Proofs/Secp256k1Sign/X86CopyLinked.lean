import Proofs.Secp256k1ECDH.X86Prefix
import Proofs.Secp256k1Sign.X86CopyReplay

namespace Crypto.Secp256k1.Sign.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64.Linked (LinkedReplay)

private theorem copy_cost (s : Cpu) : (copyEvents s 8).length ≤ 512 := by
  have count (n : Nat) : (copyEvents s n).length = n * copyCode.length := by
    induction n with
    | zero => rfl
    | succ n ih =>
      unfold copyEvents at *
      rw [Copy.trace,List.length_append,ih,ECDH.X86_64.parent_trace_length,Nat.succ_mul]
  rw [count]
  decide +kernel

theorem linked_copy_pair {os : SignImage.X86_64.System} {base : BitVec 64}
    {s t : Cpu} {b c : Bool} {left right : Authority} (hs : CopyReady s b) (ht : CopyReady t c)
    (ps : s.rip = base + 0x784#64) (pt : t.rip = base + 0x784#64)
    (stack : s.regs.get .rsp = t.regs.get .rsp)
    (ls : BoundCode os base left s) (lt : BoundCode os base right t)
    (vs : CopyAccess left s) (vt : CopyAccess right t) :
    ∃ events, LinkedReplay (family os base) left s events (copyState s 8) ∧
      LinkedReplay (family os base) right t events (copyState t 8) ∧
      events.length ≤ 512 ∧ CopyView s (copyState s 8) b 8 ∧ CopyView t (copyState t 8) c 8 := by
  have first := copy_replay hs ls ps vs 8 (by decide)
  have second := copy_replay ht lt pt vt 8 (by decide)
  rw [copy_public hs ht (ps.trans pt.symm) stack] at first
  exact ⟨_,first,second,copy_cost t,copy_prefix s b hs 8 (by decide),copy_prefix t c ht 8 (by decide)⟩

end Crypto.Secp256k1.Sign.X86_64
