import Proofs.HMACSHA256.RISCV64EntrySailPlacement
import Proofs.HKDFSHA256.RISCV64SailAcceptedOffsets

namespace Crypto.HMACSHA256.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort Crypto.Baseline
open Crypto.HKDFSHA256.RISCV64 (extract expand certified_hkdf_decode)
open Crypto.ARM64.Imported (address_reconstruct allPerm_true_iff canExec_cells_eq read8_of_cell)

set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

def extractFetchSuffix : Array UInt8 := #[0x01, 0x00]

def extractText (base p : Addr) : Prop :=
  ∃ j < extract.image.size + 2, p = routineAddress base extract + BitVec.ofNat 64 j

structure ExtractSailText (base : Addr) (s : CPU) : Prop where
  inner : EntrySailText base s
  executable : s.mem.canExec (routineAddress base extract) (extract.image.size + 2) = true
  suffix : ∀ j : Fin 2,
    s.mem.read8 (routineAddress base extract + BitVec.ofNat 64 (extract.image.size + j.val)) =
      extractFetchSuffix[j.val]!.toBitVec
private theorem local_extract_or_hmac {base : Addr} {s : CPU} {r : Routine} {op : Op}
    (member : r ∈ localBodies)
    (fetched : r.fetch (decodeAt r) Op.width (routineAddress base r) s.pc s.mem.read8 = some op)
    (hit : linkedCode base s.pc ∨ extractText base s.pc) : HMACBody r ∨ r = extract := by
  let off := (s.pc - routineAddress base r).toNat
  have fits : off < r.image.size := by
    by_contra absent
    simp only [Routine.fetch, guard, show ¬(s.pc - routineAddress base r).toNat < r.image.size from absent,
      if_neg, if_false, failure, Option.bind_none, Bind.bind, Option.bind, reduceCtorEq] at fetched
  have address := address_reconstruct (routineAddress base r) s.pc
  simp only [localBodies, List.mem_cons, List.mem_nil_iff, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact .inl .entry
  · exact .inl .key
  · exact .inl .finish
  · exact .inr rfl
  · have atPC : (s.pc - base).toNat = 320 + off := by
      rw [← address]
      exact routine_relative 320 off expand.image.size base fits (by decide +kernel)
    have bound : expand.image.size ≤ 496 := by decide +kernel
    rcases hit with linked | ⟨j, hj, point⟩
    · have intervals := linked_intervals linked
      omega
    · have here : (s.pc - base).toNat = 304 + j := by
        rw [point]
        exact routine_relative 304 j (extract.image.size + 2) base hj (by decide +kernel)
      have limit : extract.image.size + 2 = 16 := by decide +kernel
      omega


private theorem ExtractSailText.resume {base : Addr} {s : CPU} {P : Addr → Prop}
    (h : ExtractSailText base s) (p : EntrySailPlacement base) (env : MemorySchedule P)
    (sha : ∀ q, (callerImage (shaAddress base)).Contains q → P q)
    (locals : ∀ q, hmacSailPaddedText base q → P q)
    (extracts : ∀ q, extractText base q → P q) (tick : Nat) :
    ExtractSailText base (s.write (env.advance tick s)) := by
  have agree (j : Nat) (hj : j < extract.image.size + 2) :=
    env.preserves tick s _ (extracts _ ⟨j, hj, rfl⟩)
  refine ⟨h.inner.resume p env sha locals tick, ?_, ?_⟩
  · exact ((canExec_cells_eq _ _ _ _ agree).symm).trans h.executable
  · intro j
    exact (read8_of_cell _ (agree (extract.image.size + j.val) (by have := j.isLt; omega)).symm).trans (h.suffix j)

private theorem ExtractSailText.step {base : Addr} {s out : CPU} {e : List Access}
    (h : ExtractSailText base s) (step : ProgramStep base s e out) : ExtractSailText base out := by
  refine ⟨h.inner.step step, (allPerm_eq_of_perm step.perm _ _ _).trans h.executable, ?_⟩
  intro j
  have bit := (allPerm_true_iff s.mem (·.x) (routineAddress base extract) (extract.image.size + 2)).mp
    h.executable (extract.image.size + j.val) (by have := j.isLt; omega)
  have readonly : ((s.mem.perm (routineAddress base extract + BitVec.ofNat 64 (extract.image.size + j.val))).w &&
    !(s.mem.perm (routineAddress base extract + BitVec.ofNat 64 (extract.image.size + j.val))).x) = false := by
    rw [bit]
    simp
  exact (read8_of_cell _ (step.protected _ readonly)).trans (h.suffix j)

theorem ScheduledExecution.extract_placed {base : Addr} {config : Machine} {scope : BorrowScope}
    {env : MemorySchedule scope.protected} {tick : Nat} {s out : CPU} {events : List (List Access)}
    (run : ScheduledExecution base env tick s events out)
    (board : ScalarBoard config) (code : ExtractSailText base s) (placement : EntrySailPlacement base)
    (extractPlacement : RAMWindow (routineAddress base extract) (extract.image.size + 2))
    (sha : ∀ p, (callerImage (shaAddress base)).Contains p → scope.protected p)
    (locals : ∀ p, hmacSailPaddedText base p → scope.protected p)
    (extracts : ∀ p, extractText base p → scope.protected p)
    (dataRAM : ∀ p, scope.protected p → 0x80000000 ≤ p.toNat ∧ p.toNat < 0x100000000)
    (owned : ∀ event ∈ events, ∀ a ∈ event, CallAccess scope (memoryEvent a))
    (fetches : ∀ event ∈ events, ∀ p n, .fetch p n ∈ event →
      ∀ j < n, linkedCode base (p + BitVec.ofNat 64 j) ∨ extractText base (p + BitVec.ofNat 64 j)) :
    PlacedSchedule base config env tick s events out := by
  induction run with
  | nil tick s => exact .nil tick s
  | @cons tick s next out event tail head _ ih =>
    have current := code.resume placement env sha locals extracts tick
    have future := ih (current.step head) (fun es he => owned es (List.mem_cons_of_mem _ he))
      (fun es he => fetches es (List.mem_cons_of_mem _ he))
    have grant (a : Access) (ha : a ∈ event) := owned event List.mem_cons_self a ha
    cases head with
    | @hmac r _ op member fetched allowed =>
      have positive := fetched_positive fetched
      have hit := fetches _ List.mem_cons_self s.pc op.width List.mem_cons_self 0 positive
      rcases local_extract_or_hmac member fetched (by simpa using hit) with family | rfl
      · exact .localStep member fetched allowed
          (localSailStep_of_linked_fetch (LocalDecodeCertificate.hmac_body family board fetched)
            (current.inner.localExec r family) (placement.localImage r family) fetched allowed dataRAM grant) future
      · have unrelated (h : HMACBody extract) : False := by
          change HMACBody (Crypto.HKDFSHA256.RISCV64.extract) at h
          cases h
        exact .localStep member fetched allowed
          (localSailStep_of_linked_fetch (certified_hkdf_decode board member unrelated fetched)
            current.executable extractPlacement fetched allowed dataRAM grant) future
    | sha checked =>
      exact .sha checked (shaSailStep_of_linked_fetch board current.inner.shaLoaded current.inner.shaExec placement.sha
        placement.shaAligned checked dataRAM grant sha_certificate_at_accepted) future

end Crypto.HMACSHA256.RISCV64
