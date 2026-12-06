import Proofs.KzgCellChallenge.RISCVRecordLoop
import Proofs.KzgCellChallenge.RISCVFrame
import Proofs.Poly1305.RISCV64TraceFlow

set_option maxRecDepth 8192

namespace Crypto.Kzg.CellChallenge.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access reg_zero)
open Crypto.Poly1305.RISCV64 (Op PublicFlow publicPath public_path observations execute)
open Crypto.HMACSHA256.RISCV64 (runOpsEvents enter_events return_events)

theorem public_observations {ops : List Op} {known : List Reg} {s t : CPU}
    (valid : (publicPath ops known).isSome = true) (pc : s.pc = t.pc)
    (regs : ∀ r ∈ known, s.reg r = t.reg r) : observations ops s = observations ops t := by
  obtain ⟨_, accepted⟩ := Option.isSome_iff_exists.mp valid
  exact (public_path accepted ⟨pc, regs⟩).1

theorem observed_append (a b : List Op) (s : CPU) :
    observations (a ++ b) s = observations a s ++ observations b (execute a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.cons_append, observations, ih, execute, List.foldl_cons]

theorem prologue_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    observations frameCode s = observations frameCode t := by
  unfold frameCode
  rw [Crypto.Kzg.Challenge.RISCV64.occurrences_lift, Crypto.Kzg.Challenge.RISCV64.occurrences_lift,
    enter_events, enter_events, pc, sp]

theorem guard_public {s t : CPU} (loop : Loop) (pc : s.pc = t.pc)
    (index : s.reg 23#5 = t.reg 23#5) (limit : s.reg loop.limit = t.reg loop.limit) :
    observations loop.guard s = observations loop.guard t := by
  have valid : (publicPath loop.guard [23#5, loop.limit]).isSome = true := by cases loop <;> decide +kernel
  apply public_observations valid pc
  intro r hit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl
  · exact index
  · exact limit

theorem back_public {s t : CPU} (loop : Loop) (pc : s.pc = t.pc) :
    observations loop.back s = observations loop.back t := by
  have valid : (publicPath loop.back []).isSome = true := by cases loop <;> decide +kernel
  exact public_observations valid pc (fun _ h => (List.not_mem_nil h).elim)

private theorem one_copy_public {s t : CPU} (pc : s.pc = t.pc)
    (source : s.reg 14#5 = t.reg 14#5) (dest : s.reg 22#5 = t.reg 22#5) (count : s.reg 15#5 = t.reg 15#5) :
    observations copyOps s = observations copyOps t := by
  have cert : (publicPath copyOps [0#5,14#5,22#5,15#5]).isSome = true := by decide +kernel
  apply public_observations cert pc
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with h | h | h | h <;> subst r
  · exact (reg_zero s).trans (reg_zero t).symm
  · exact source
  · exact dest
  · exact count

theorem copy_public {s t : CPU} (words done : Nat) (positive : 0 < words) (bound : 8 * words < 2 ^ 64)
    (fits : done ≤ words) (left : CopyRights s words) (right : CopyRights t words)
    (pc : s.pc = t.pc) (source : s.reg 14#5 = t.reg 14#5) (dest : s.reg 22#5 = t.reg 22#5)
    (sc : s.reg 15#5 = BitVec.ofNat 64 (8 * words)) (tc : t.reg 15#5 = BitVec.ofNat 64 (8 * words)) :
    observations (copyRounds done) s = observations (copyRounds done) t := by
  induction done with
  | zero => rfl
  | succ done ih =>
    have l := copy_prefix s words done positive bound (by omega) sc left.separate
    have r := copy_prefix t words done positive bound (by omega) tc right.separate
    simp only [copyRounds, observed_append, ih (by omega : done ≤ words), copy_rounds_exec]
    rw [one_copy_public (by rw [l.pc, r.pc, pc]) (by rw [l.source, r.source, source])
      (by rw [l.dest, r.dest, dest]) (l.count.trans r.count.symm)]

theorem write_public {s t : CPU} (site : EndianSite) (pc : s.pc = t.pc)
    (dst : s.reg site.dest = t.reg site.dest) :
    observations (endianCode site) s = observations (endianCode site) t := by
  have valid : (publicPath (endianCode site) [site.dest]).isSome = true := by cases site <;> decide +kernel
  exact public_observations valid pc (fun r h => by obtain rfl := List.mem_singleton.mp h; exact dst)

theorem call_args_public {s t : CPU} (hash : Bool) (pc : s.pc = t.pc) :
    observations (callArgs hash) s = observations (callArgs hash) t := by
  have valid : (publicPath (callArgs hash) []).isSome = true := by cases hash <;> decide +kernel
  exact public_observations valid pc (fun _ h => (List.not_mem_nil h).elim)

end Crypto.Kzg.CellChallenge.RISCV64
