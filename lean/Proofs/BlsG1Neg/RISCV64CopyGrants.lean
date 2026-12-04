import Proofs.BlsG1Neg.RISCV64CopyTrace
import Proofs.RISCV64.RegionPermissions

namespace Crypto.BlsG1Neg.RISCV64

open Crypto.RISCV64 (Access Addr CPU InRegion Width)
open Crypto.Poly1305.RISCV64 (DataGrants)

private theorem copy_word_in_bounds {e : List Access} {a : Access} {pc src dst : Addr}
    (seen : e ∈ copyEvents pc src dst) (belongs : a ∈ e) (data : a.isData = true) :
    a = .read src .double ∨ a = .write dst .double := by
  simp only [copyEvents, List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at belongs
  · rcases belongs with rfl | rfl
    · cases data
    · exact .inl rfl
  · rcases belongs with rfl | rfl
    · cases data
    · exact .inr rfl
  all_goals subst a; cases data

private theorem copy_bounds (n : Nat) (pc src dst : Addr) :
    ∀ e ∈ copyEventsSeries pc src dst n, ∀ a ∈ e, a.isData = true →
      (∃ p, a = .read p .double ∧ InRegion src (8 * n) p .double) ∨
      (∃ p, a = .write p .double ∧ InRegion dst (8 * n) p .double) := by
  induction n generalizing src dst with
  | zero => simp [copyEventsSeries]
  | succ n ih =>
    intro e he a ha data
    rw [copyEventsSeries, List.mem_append] at he
    rcases he with one | rest
    · rcases copy_word_in_bounds one ha data with h | h
      · exact .inl ⟨src, h, 0, by change 0 + 8 ≤ 8 * (n + 1); omega, rfl, (BitVec.add_zero _).symm⟩
      · exact .inr ⟨dst, h, 0, by change 0 + 8 ≤ 8 * (n + 1); omega, rfl, (BitVec.add_zero _).symm⟩
    · have shifted := ih (src + 8#64) (dst + 8#64) e rest a ha data
      rcases shifted with ⟨p, hp, reads⟩ | ⟨p, hp, writes⟩
      · exact .inl ⟨p, hp, reads.enclose (by omega : 8 + 8 * n ≤ 8 * (n + 1)) (by decide)⟩
      · exact .inr ⟨p, hp, writes.enclose (by omega : 8 + 8 * n ≤ 8 * (n + 1)) (by decide)⟩

theorem copy_accesses (n : Nat) (s : CPU) (fits : n < 2 ^ 64)
    (counter : s.reg 7#5 = BitVec.ofNat 64 n)
    (sourceAligned : (s.reg 29#5).toNat % 8 = 0)
    (destinationAligned : (s.reg 30#5).toNat % 8 = 0)
    (readable : s.mem.canRead (s.reg 29#5) (8 * n) = true)
    (writable : s.mem.canWrite (s.reg 30#5) (8 * n) = true) :
    DataGrants (copyIterations n) s := by
  apply data_grants_of_observations
  intro e he a ha data
  rw [copy_trace n s fits counter] at he
  rcases copy_bounds n s.pc _ _ e he a ha data with ⟨p, rfl, input⟩ | ⟨p, rfl, output⟩
  · exact input.permitted_read sourceAligned readable
  · exact output.permitted_write destinationAligned writable

end Crypto.BlsG1Neg.RISCV64
