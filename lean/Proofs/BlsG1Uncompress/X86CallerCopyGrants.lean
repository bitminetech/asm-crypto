import Proofs.BlsG1Uncompress.X86OutputReplay

set_option maxRecDepth 24000
namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.BlsG1Neg.X86_64 (copyEvents copyEventsSeries observations)

theorem copy_series_accesses {pc src dst : Val} {n : Nat} {e : Event} {a : DataAccess}
    (event : e ∈ copyEventsSeries pc src dst n) (access : a ∈ e.2.2) :
    ∃ i < n, a = ⟨false, src + BitVec.ofNat 64 (8 * i), 8⟩ ∨
      a = ⟨true, dst + BitVec.ofNat 64 (8 * i), 8⟩ := by
  induction n generalizing pc src dst with
  | zero => simp [copyEventsSeries] at event
  | succ n ih =>
    rw [copyEventsSeries, List.mem_append] at event
    rcases event with first | rest
    · simp only [copyEvents, List.mem_cons, List.not_mem_nil, or_false] at first
      rcases first with rfl | rfl | rfl | rfl
      · exact ⟨0, by omega, Or.inl (by simpa using List.mem_singleton.mp access)⟩
      · exact ⟨0, by omega, Or.inr (by simpa using List.mem_singleton.mp access)⟩
      · cases access
      · cases access
    · obtain ⟨i, fits, read | write⟩ := ih rest
      · refine ⟨i + 1, by omega, Or.inl ?_⟩
        rw [read, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + 8 * i = 8 * (i + 1) by omega]
      · refine ⟨i + 1, by omega, Or.inr ?_⟩
        rw [write, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + 8 * i = 8 * (i + 1) by omega]

theorem copy_region_byte {ptr p : Val} {n i : Nat} {write : Bool}
    (valid : (Region.mk ptr (8 * n)).Valid) (fits : i < n)
    (hit : DataByte ⟨write, ptr + BitVec.ofNat 64 (8 * i), 8⟩ p) :
    (Region.mk ptr (8 * n)).Contains p := by
  obtain ⟨j, bound, rfl⟩ := hit
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ valid _ (by change j < 8 at bound; change 8 * i + j < 8 * n; omega)

theorem copy_region_grants {n : Nat} {s : Cpu} {rights : Authority} {ops : List Instr}
    {setup : List Event} {pc src dst : Val}
    (seen : observations ops s = setup ++ copyEventsSeries pc src dst n)
    (registerOnly : ∀ e ∈ setup, e.2.2 = [])
    (support : ∀ i ∈ ops, ∀ t, (Crypto.BlsFpNeg.X86_64.localAccesses t i).isSome = true)
    (srcValid : (Region.mk src (8 * n)).Valid) (dstValid : (Region.mk dst (8 * n)).Valid)
    (read : ∀ p, (Region.mk src (8 * n)).Contains p → canonical p = true ∧ rights.readable p)
    (write : ∀ p, (Region.mk dst (8 * n)).Contains p → canonical p = true ∧ rights.writable p) :
    DataGrants rights ops s := by
  apply grants_from_events _ _ _ _ support
  intro e member a access p hit
  rw [seen, List.mem_append] at member
  rcases member with first | later
  · rw [registerOnly _ first] at access
    cases access
  · obtain ⟨i, fits, load | store⟩ := copy_series_accesses later access
    · subst a
      exact read p (copy_region_byte srcValid fits hit)
    · subst a
      exact write p (copy_region_byte dstValid fits hit)

end Crypto.BlsG1Uncompress.X86_64

