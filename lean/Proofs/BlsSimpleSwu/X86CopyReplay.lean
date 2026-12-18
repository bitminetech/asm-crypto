import Proofs.BlsSimpleSwu.X86ReturnReplay
import Proofs.BlsG1Neg.X86CopyTrace
import Proofs.ARM64.ImportedCallerEntry
import Proofs.BlsSimpleSwu.X86Copy

set_option maxRecDepth 30000
set_option maxHeartbeats 7000000

namespace Crypto.BlsSimpleSwu.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG1Uncompress.X86_64 (DataGrants wrapper_replay_image wrapper_observations_length)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (leaWord lea_word_effect)
open Crypto.BlsG1Neg (copyRegion)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority observations replay_observes observations_append
  copySequence copyEventsSeries copy_sequence_events)


def copyOffset (point : Bool) : Nat := if point then 773 else 427

theorem copy_checked (fast point : Bool) : checkFragment fast (copyOffset point) (copyBlock point) = true := by
  cases point
  · exact copyX_checked fast
  · exact copyPoint_checked fast

def sourceLea (point : Bool) := leaWord .rcx .rsp (if point then 480 else 288) 8
def targetLea (point : Bool) := if point then leaWord .rdx .rbx 0 3 else leaWord .rdx .rsp 480 8

theorem copy_observations (point : Bool) (s : Cpu) (live : s.ms = none) :
    observations (copyBlock point) s =
      [(s.rip, sourceLea point, []), (s.rip + 8#64, targetLea point, [])] ++
        copyEventsSeries (s.rip + (if point then 11#64 else 16#64)) (copySource point s)
          (copyTarget point s) (words point) := by
  rw [copy_shape, observations_append]
  have setup : execute (copySetup point) s =
      { s with
        regs := (s.regs.set .rcx (copySource point s)).set .rdx (copyTarget point s),
        rip := s.rip + (if point then 11#64 else 16#64) } := by
    cases point <;> simp only [copySetup, execute, List.foldl_cons, List.foldl_nil,
      if_true, Bool.false_eq_true, if_false] <;>
      rw [lea_word_effect _ _ _ _ _ live, lea_word_effect _ _ _ _ _ (by exact live)] <;>
      simp (config := {decide := true}) [copySource, copyTarget, Regs.get_set_ne, BitVec.add_assoc]
  rw [setup, copy_sequence_events _ _ (by exact live)]
  cases point <;> simp (config := {decide := true}) [observations, copySetup, sourceLea, targetLea, leaWord, fromReg,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    step, Cpu.stopped, live, Cpu.setReg, Cpu.setRip,
    Ea.offset, Regs.get_set_ne, Regs.get_set_same]

structure CopyAccess (point : Bool) (rights : Authority) (s : Cpu) : Prop where
  readValid : (copyRegion (copySource point s) (words point)).Valid
  writeValid : (copyRegion (copyTarget point s) (words point)).Valid
  apart : (copyRegion (copySource point s) (words point)).Disjoint
    (copyRegion (copyTarget point s) (words point))
  read : ∀ p, (copyRegion (copySource point s) (words point)).Contains p → canonical p = true ∧ rights.readable p
  write : ∀ p, (copyRegion (copyTarget point s) (words point)).Contains p → canonical p = true ∧ rights.writable p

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

theorem CopyAccess.data {point : Bool} {rights : Authority} {s : Cpu}
    (h : CopyAccess point rights s) (live : s.ms = none) : DataGrants rights (copyBlock point) s := by
  apply grants_from_events _ _ _ _ (checked_supported (copy_checked false point))
  intro e member a access p hit
  rw [copy_observations _ _ live, List.mem_append] at member
  rcases member with first | later
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at first
    rcases first with rfl | rfl <;> cases access
  · obtain ⟨i, fits, load | store⟩ := copy_series_accesses later access
    · subst a
      exact h.read p (copy_region_byte h.readValid fits hit)
    · subst a
      exact h.write p (copy_region_byte h.writeValid fits hit)

theorem copy_paired (fast point : Bool) {base : Val} {rightsA rightsB : Authority} (a b : Cpu)
    (pcA : a.rip = base + BitVec.ofNat 64 (copyOffset point)) (pcB : b.rip = base + BitVec.ofNat 64 (copyOffset point))
    (imageA : loaded (instructions fast) base a) (imageB : loaded (instructions fast) base b)
    (entryA : CodeAuthority (instructions fast) base rightsA)
    (entryB : CodeAuthority (instructions fast) base rightsB)
    (liveA : a.ms = none) (liveB : b.ms = none)
    (sameStack : a.regs.get .rsp = b.regs.get .rsp) (sameOut : a.regs.get .rbx = b.regs.get .rbx)
    (ha : CopyAccess point rightsA a) (hb : CopyAccess point rightsB b) :
    ∃ events, LinkedReplay (profileWrapperFamily fast base) rightsA a events (execute (copyBlock point) a) ∧
      LinkedReplay (profileWrapperFamily fast base) rightsB b events (execute (copyBlock point) b) ∧
      OutputCopied point a (execute (copyBlock point) a) ∧ OutputCopied point b (execute (copyBlock point) b) ∧ events.length = (copyBlock point).length := by
  have factsA := copy_output point a liveA ha.readValid ha.writeValid ha.apart
  have factsB := copy_output point b liveB hb.readValid hb.writeValid hb.apart
  obtain ⟨eventsA, runA⟩ := wrapper_replay_image (copy_checked fast point) pcA imageA entryA (ha.data liveA) factsA.live
  obtain ⟨eventsB, runB⟩ := wrapper_replay_image (copy_checked fast point) pcB imageB entryB (hb.data liveB) factsB.live
  have matched : eventsA = eventsB := by
    rw [replay_observes runA, replay_observes runB, copy_observations point a liveA,
      copy_observations point b liveB, pcA, pcB, copySource, copyTarget, copySource, copyTarget, sameStack, sameOut]
  exact ⟨eventsA, profile_wrapper_linked runA, profile_wrapper_linked (matched.symm ▸ runB), factsA, factsB, by rw [replay_observes runA, wrapper_observations_length]⟩

#print axioms copy_checked
#print axioms copy_observations
#print axioms copy_series_accesses
#print axioms copy_region_byte
#print axioms CopyAccess.data
#print axioms copy_paired

end Crypto.BlsSimpleSwu.X86_64
