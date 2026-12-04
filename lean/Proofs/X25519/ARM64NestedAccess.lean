import Proofs.X25519.ARM64CallFrame
import Proofs.X25519.ARM64Readable

namespace Crypto.X25519.Ladder.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (checkStraightLine_permitted)

theorem InvokedSwap.keeps_read {base : BitVec 64} {i : Fin 24} {s out : Arm64.State}
    {left right : Slot} {swap : Bool} (run : InvokedSwap base i left right swap s out)
    (p : BitVec 64) (n : Nat) (read : s.mem.canRead p n = true) :
    out.mem.canRead p n = true := by
  obtain ⟨prepared, _, _, prep, _, body⟩ := run.trace
  have exactPrep := replay_state prep
  subst prepared
  have mem := swapPrepared_memory i s
  exact replay_readable body (checkStraightLine_permitted Crypto.X25519Cswap.ARM64.image_checked)
    p n (mem.symm ▸ read)

theorem InvokedSwap.keeps_write {base : BitVec 64} {i : Fin 24} {s out : Arm64.State}
    {left right : Slot} {swap : Bool} (run : InvokedSwap base i left right swap s out)
    (p : BitVec 64) (n : Nat) :
    out.mem.canWrite p n = s.mem.canWrite p n := by
  obtain ⟨prepared, _, _, prep, _, body⟩ := run.trace
  have exactPrep := replay_state prep
  subst prepared
  have mem := swapPrepared_memory i s
  have kept a := (replay_mem_permissions body
    (checkStraightLine_permitted Crypto.X25519Cswap.ARM64.image_checked) a).trans
      (congrArg (fun m : Arm64.Memory => m.perm a) mem)
  apply Bool.eq_iff_iff.mpr
  simp only [Arm64.Memory.canWrite, allPerm_true_iff, kept]

theorem InvokedWork.keeps_read {base : BitVec 64} {i : Fin 24} {job : Work}
    {s out : Arm64.State} (run : InvokedWork base i job s out)
    (p : BitVec 64) (n : Nat) (read : s.mem.canRead p n = true) :
    out.mem.canRead p n = true := by
  obtain ⟨_, _, _, _, _, effect, _⟩ := run.lowered
  exact effect.readable p n read

theorem InvokedWork.keeps_write {base : BitVec 64} {i : Fin 24} {job : Work}
    {s out : Arm64.State} (run : InvokedWork base i job s out) (p : BitVec 64) (n : Nat) :
    out.mem.canWrite p n = s.mem.canWrite p n := by
  obtain ⟨prepared, _, path, _, ⟨_, body⟩, _, _⟩ := run.lowered
  have equal := replay_state path
  subst prepared
  change Crypto.Poly1305.ARM64.Replay _ (swapPrepared i s) _ _ out at body
  have kept a := (replay_mem_permissions body (allWorkLocal job) a).trans
    (congrArg (fun m : Arm64.Memory => m.perm a) (swapPrepared_memory i s))
  apply Bool.eq_iff_iff.mpr
  simp only [Arm64.Memory.canWrite, allPerm_true_iff, kept]

theorem WorkCalls.keeps_read {base : BitVec 64} {index length : Nat} {s out : Arm64.State}
    (run : WorkCalls base index length s out) (p : BitVec 64) (n : Nat)
    (read : s.mem.canRead p n = true) : out.mem.canRead p n = true := by
  induction run with
  | nil => exact read
  | cons _ first _ ih => exact ih (first.keeps_read p n read)

theorem WorkCalls.keeps_write {base : BitVec 64} {index length : Nat} {s out : Arm64.State}
    (run : WorkCalls base index length s out) (p : BitVec 64) (n : Nat) :
    out.mem.canWrite p n = s.mem.canWrite p n := by
  induction run with
  | nil => rfl
  | cons _ first _ ih => exact ih.trans (first.keeps_write p n)

end Crypto.X25519.Ladder.ARM64
