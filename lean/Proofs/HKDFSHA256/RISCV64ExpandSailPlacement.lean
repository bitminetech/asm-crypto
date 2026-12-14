import Models.HKDFExpandProfiles
import Proofs.HKDFSHA256.RISCV64ExpandFetch
import Proofs.HKDFSHA256.RISCV64SailAcceptedOffsets
import Proofs.HMACSHA256.RISCV64EntrySailPlacement

namespace Crypto.HKDFSHA256.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort Crypto.Baseline
open Crypto.HMACSHA256 (Routine)
open Crypto.HMACSHA256.RISCV64
  (key finish entry localBodies decodeAt shaAddress routineAddress routine_relative fetched_positive
    HMACBody ScheduledExecution ProgramStep PlacedSchedule LocalDecodeCertificate allPerm_eq_of_perm
    hmacSailSuffix localSailStep_of_linked_fetch shaSailStep_of_linked_fetch)
open Crypto.ARM64.Imported (address_reconstruct allPerm_true_iff canExec_cells_eq read8_of_cell caller_region_contains_offset)

set_option maxRecDepth 16384
set_option maxHeartbeats 3200000

private theorem sha_relative {base p : Addr} (hit : (callerImage (shaAddress base)).Contains p) :
    2^64 - 2912 ≤ (p - base).toNat := by
  let start := shaAddress base
  have lower : start.toNat ≤ p.toNat := hit.1
  have upper : p.toNat < start.toNat + image.size := hit.2
  let j := p.toNat - start.toNat
  have within : j < image.size := by omega
  have delta : (p - start).toNat = j := by
    rw [BitVec.toNat_sub]
    have modulus := start.isLt
    have eq : 2^64 - start.toNat + p.toNat = 2^64 + j := by omega
    rw [eq, Nat.add_mod_left, Nat.mod_eq_of_lt (by have := p.isLt; omega)]
  have address := address_reconstruct start p
  rw [delta] at address
  have offset : p - base = (-2912#64) + BitVec.ofNat 64 j := by
    rw [← address]
    change (base + (-2912#64) + BitVec.ofNat 64 j) - base = _
    rw [BitVec.add_assoc, BitVec.add_comm base, BitVec.add_sub_cancel]
  rw [offset, BitVec.toNat_add, BitVec.toNat_ofNat]
  have bound : image.size ≤ 2912 := by decide +kernel
  have jlimit : j < 2^64 := by omega
  rw [Nat.mod_eq_of_lt jlimit]
  change 2^64 - 2912 ≤ (18446744073709548704 + j) % 2^64
  rw [Nat.mod_eq_of_lt (by omega)]
  omega


def ExpandLocalBody (r : Routine) : Prop := r = expand ∨ r = key ∨ r = finish

def expandPaddedText (base p : Addr) : Prop :=
  ∃ r, ExpandLocalBody r ∧ ∃ j < r.image.size + 2, p = routineAddress base r + BitVec.ofNat 64 j

private theorem region_delta (r : Region) (p : Addr) (hit : r.Contains p) :
    (p - r.base).toNat < r.bytes := by
  have low := hit.1
  have high := hit.2
  rw [BitVec.toNat_sub_of_le low]
  omega

theorem local_expand_only {base : Addr} {s : CPU} {r : Routine} {op : Crypto.HMACSHA256.RISCV64.Op}
    (member : r ∈ localBodies)
    (fetched : r.fetch (decodeAt r) Crypto.HMACSHA256.RISCV64.Op.width (routineAddress base r) s.pc s.mem.read8 = some op)
    (point : expandCode base s.pc) : ExpandLocalBody r := by
  let off := (s.pc - routineAddress base r).toNat
  have fits : off < r.image.size := by
    by_contra absent
    simp only [Routine.fetch, guard, show ¬(s.pc - routineAddress base r).toNat < r.image.size from absent,
      if_neg, if_false, failure, Option.bind_none, Bind.bind, Option.bind, reduceCtorEq] at fetched
  have atPC := address_reconstruct (routineAddress base r) s.pc
  have afterExtract : 320 ≤ (s.pc - base).toNat := by
    rcases point with ex | ky | fn | sha
    · have delta := region_delta _ _ ex
      have address := address_reconstruct (routineAddress base expand) s.pc
      rw [← address]
      have relative := routine_relative 320 ((s.pc - routineAddress base expand).toNat) expand.image.size base
        delta (by decide +kernel)
      exact relative ▸ Nat.le_add_right 320 _
    · have delta := region_delta _ _ ky
      have address := address_reconstruct (routineAddress base key) s.pc
      rw [← address]
      have relative := routine_relative 816 ((s.pc - routineAddress base key).toNat) key.image.size base
        delta (by decide +kernel)
      exact relative ▸ Nat.le_trans (by decide : 320 ≤ 816) (Nat.le_add_right 816 _)
    · have delta := region_delta _ _ fn
      have address := address_reconstruct (routineAddress base finish) s.pc
      rw [← address]
      have relative := routine_relative 992 ((s.pc - routineAddress base finish).toNat) finish.image.size base
        delta (by decide +kernel)
      exact relative ▸ Nat.le_trans (by decide : 320 ≤ 992) (Nat.le_add_right 992 _)
    · exact Nat.le_trans (by decide +kernel) (sha_relative sha)
  simp only [localBodies, List.mem_cons, List.mem_nil_iff, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exfalso
    have relative : (s.pc - base).toNat = 0 + off := by
      rw [← atPC]
      exact routine_relative 0 off entry.image.size base fits (by decide +kernel)
    have size : entry.image.size < 320 := by decide +kernel
    omega
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)
  · exfalso
    have relative : (s.pc - base).toNat = 304 + off := by
      rw [← atPC]
      exact routine_relative 304 off extract.image.size base fits (by decide +kernel)
    have size : extract.image.size ≤ 16 := by decide +kernel
    omega
  · exact .inl rfl


def expandSailSuffix (r : Routine) : Array UInt8 :=
  if r.offset = expand.offset then ExpandProfile.riscvReturnFetchSuffix else hmacSailSuffix r

structure ExpandSailText (base : Addr) (s : CPU) : Prop where
  shaLoaded : ImageLoaded (shaAddress base) s.mem
  shaReadOnly : ImageReadOnly (shaAddress base) s.mem
  shaExec : s.mem.canExec (shaAddress base) (codeEnd + 2) = true
  localExec : ∀ r, ExpandLocalBody r → s.mem.canExec (routineAddress base r) (r.image.size + 2) = true
  suffix : ∀ r, ExpandLocalBody r → ∀ j : Fin 2,
    s.mem.read8 (routineAddress base r + BitVec.ofNat 64 (r.image.size + j.val)) =
      (expandSailSuffix r)[j.val]!.toBitVec

structure ExpandSailPlacement (base : Addr) : Prop where
  sha : RAMWindow (shaAddress base) image.size
  shaAligned : (shaAddress base).toNat % 8 = 0
  localImage : ∀ r, ExpandLocalBody r → RAMWindow (routineAddress base r) (r.image.size + 2)

private theorem ExpandSailText.resume {base : Addr} {s : CPU} {P : Addr → Prop}
    (h : ExpandSailText base s) (p : ExpandSailPlacement base) (env : MemorySchedule P)
    (sha : ∀ q, (callerImage (shaAddress base)).Contains q → P q)
    (locals : ∀ tick state q, expandPaddedText base q → (env.advance tick state).cells q = state.mem.cells q)
    (tick : Nat) : ExpandSailText base (s.write (env.advance tick s)) := by
  have agrees (i : Nat) (within : i < image.size) :=
    env.preserves tick s _ (sha _ (caller_region_contains_offset (callerImage (shaAddress base))
      p.sha.noWrap i within))
  have atLocal (r : Routine) (body : ExpandLocalBody r) (j : Nat) (inside : j < r.image.size + 2) :=
    locals tick s _ ⟨r, body, j, inside, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i inside
    exact (read8_of_cell _ (agrees i inside).symm).trans (h.shaLoaded i inside)
  · intro i inside
    have stable := agrees i inside
    change s.mem.cells (shaAddress base + BitVec.ofNat 64 i) =
      (env.advance tick s).cells (shaAddress base + BitVec.ofNat 64 i) at stable
    have previous := h.shaReadOnly i inside
    simp only [Arm64.Memory.perm] at previous
    simp only [memory_write, Arm64.Memory.perm, ← stable, previous]
  · exact ((canExec_cells_eq _ _ _ _ (fun j hj => agrees j
      (hj.trans_le (by decide +kernel)))).symm).trans h.shaExec
  · intro r body
    exact (canExec_cells_eq _ _ _ _ (atLocal r body)).trans (h.localExec r body)
  · intro r body j
    exact (read8_of_cell _ (atLocal r body (r.image.size + j.val) (by have := j.isLt; omega))).trans
      (h.suffix r body j)

private theorem ExpandSailText.step {base : Addr} {s out : CPU} {e : List Access}
    (h : ExpandSailText base s) (step : ProgramStep base s e out) : ExpandSailText base out := by
  refine ⟨?_, ?_, (allPerm_eq_of_perm step.perm _ _ _).trans h.shaExec,
    fun r family => (allPerm_eq_of_perm step.perm _ _ _).trans (h.localExec r family), ?_⟩
  · intro j hj
    exact (read8_of_cell _ (step.protected _ (h.shaReadOnly j hj))).trans (h.shaLoaded j hj)
  · intro j hj
    change ((out.mem.perm _).w && !(out.mem.perm _).x) = false
    rw [step.perm]
    exact h.shaReadOnly j hj
  · intro r family j
    have bit := (allPerm_true_iff s.mem (·.x) (routineAddress base r) (r.image.size + 2)).mp
      (h.localExec r family) (r.image.size + j.val) (by have := j.isLt; omega)
    have readonly : ((s.mem.perm (routineAddress base r + BitVec.ofNat 64 (r.image.size + j.val))).w &&
        !(s.mem.perm (routineAddress base r + BitVec.ofNat 64 (r.image.size + j.val))).x) = false := by
      rw [bit]
      simp
    exact (read8_of_cell _ (step.protected _ readonly)).trans (h.suffix r family j)

theorem expand_placed {base : Addr} {config : Machine} {scope : BorrowScope}
    {env : MemorySchedule scope.protected} {tick : Nat} {s out : CPU} {events : List (List Access)}
    (run : ScheduledExecution base env tick s events out)
    (board : ScalarBoard config) (code : ExpandSailText base s) (placement : ExpandSailPlacement base)
    (locals : ∀ tick state q, expandPaddedText base q → (env.advance tick state).cells q = state.mem.cells q)
    (sha : ∀ p, (callerImage (shaAddress base)).Contains p → scope.protected p)
    (dataRAM : ∀ p, scope.protected p → 0x80000000 ≤ p.toNat ∧ p.toNat < 0x100000000)
    (owned : ∀ event ∈ events, ∀ a ∈ event, CallAccess scope (memoryEvent a))
    (fetches : ∀ event ∈ events, ∀ p n, .fetch p n ∈ event →
      ∀ j < n, expandCode base (p + BitVec.ofNat 64 j)) : PlacedSchedule base config env tick s events out := by
  induction run with
  | nil tick s => exact .nil tick s
  | @cons tick s next out event tail head _ ih =>
    have current := code.resume placement env sha locals tick
    have future := ih (current.step head) (fun es he => owned es (List.mem_cons_of_mem _ he))
      (fun es he => fetches es (List.mem_cons_of_mem _ he))
    have grant (a : Access) (ha : a ∈ event) := owned event List.mem_cons_self a ha
    cases head with
    | @hmac r state op member fetched allowed =>
      have positive := fetched_positive fetched
      have hit := fetches _ List.mem_cons_self s.pc op.width List.mem_cons_self 0 positive
      have family : ExpandLocalBody r := local_expand_only member fetched (by simpa using hit)
      have certificate : LocalDecodeCertificate base config r (s.write (env.advance tick s)) op := by
        rcases family with eq | eq | eq
        · subst r
          have unrelated (h : HMACBody expand) : False := by cases h
          exact certified_hkdf_decode board member unrelated fetched
        · subst r
          exact LocalDecodeCertificate.hmac_body .key board fetched
        · subst r
          exact LocalDecodeCertificate.hmac_body .finish board fetched
      exact .localStep member fetched allowed
        (localSailStep_of_linked_fetch certificate (current.localExec r family)
          (placement.localImage r family) fetched allowed dataRAM grant) future
    | sha checked =>
      exact .sha checked (shaSailStep_of_linked_fetch board current.shaLoaded current.shaExec placement.sha
        placement.shaAligned checked dataRAM grant sha_certificate_at_accepted) future

end Crypto.HKDFSHA256.RISCV64
