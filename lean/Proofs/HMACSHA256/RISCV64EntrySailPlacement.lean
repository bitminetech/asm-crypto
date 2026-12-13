import Proofs.HMACSHA256.RISCV64EntryFetch
import Proofs.HMACSHA256.RISCV64FinishSailPlacement
import Models.HMACEntryProfiles

namespace Crypto.HMACSHA256.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort Crypto.Baseline
open Crypto.ARM64.Imported (address_reconstruct caller_region_contains_offset allPerm_true_iff
  canExec_cells_eq read8_of_cell)

set_option maxRecDepth 16384
set_option maxHeartbeats 500000

def hmacSailSuffix (r : Routine) : Array UInt8 :=
  if r.offset = entry.offset then EntryProfile.riscvReturnFetchSuffix
  else if r.offset = key.offset then KeyProfile.riscvReturnFetchSuffix
  else FinishProfile.riscvReturnFetchSuffix

def hmacSailPaddedText (base p : Addr) : Prop :=
  ∃ r, HMACBody r ∧ ∃ j < r.image.size + 2, p = routineAddress base r + BitVec.ofNat 64 j

def entrySailBorrow (base : Addr) (s : CPU) (n m cap : Nat) : BorrowScope where
  shared p := (entryBorrow base s n m cap).shared p ∨ hmacSailPaddedText base p
  exclusive := (entryBorrow base s n m cap).exclusive

theorem entry_borrow_embeds (base : Addr) (s : CPU) (n m cap : Nat) {p : Addr}
    (h : (entryBorrow base s n m cap).protected p) : (entrySailBorrow base s n m cap).protected p :=
  h.imp Or.inl id

structure EntrySailPlacement (base : Addr) : Prop where
  sha : RAMWindow (shaAddress base) image.size
  shaAligned : (shaAddress base).toNat % 8 = 0
  localImage : ∀ r, HMACBody r → RAMWindow (routineAddress base r) (r.image.size + 2)

structure EntrySailText (base : Addr) (s : CPU) : Prop where
  shaLoaded : ImageLoaded (shaAddress base) s.mem
  shaReadOnly : ImageReadOnly (shaAddress base) s.mem
  shaExec : s.mem.canExec (shaAddress base) (codeEnd + 2) = true
  localExec : ∀ r, HMACBody r → s.mem.canExec (routineAddress base r) (r.image.size + 2) = true
  suffix : ∀ r, HMACBody r → ∀ j : Fin 2,
    s.mem.read8 (routineAddress base r + BitVec.ofNat 64 (r.image.size + j.val)) = (hmacSailSuffix r)[j.val]!.toBitVec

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

private theorem routine_relative (d off limit : Nat) (base : Addr) (fit : off < limit)
    (small : d + limit < 2^64) :
    ((base + BitVec.ofNat 64 d + BitVec.ofNat 64 off) - base).toNat = d + off := by
  rw [BitVec.add_assoc, BitVec.add_comm base, BitVec.add_sub_cancel, ← BitVec.ofNat_add, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

private theorem linked_intervals {base p : Addr} (hit : linkedCode base p) :
    (p - base).toNat < 304 ∨ 816 ≤ (p - base).toNat := by
  rcases hit with sha | ⟨r, family, inside⟩
  · right
    exact Nat.le_trans (by decide) (sha_relative sha)
  · have address := address_reconstruct (routineAddress base r) p
    let off := (p - routineAddress base r).toNat
    rcases family with rfl | rfl | rfl
    · left
      have relative : (p - base).toNat = 0 + off := by
        rw [← address]
        exact routine_relative 0 off entry.image.size base inside (by decide +kernel)
      have bound : entry.image.size ≤ 304 := by decide +kernel
      change off < entry.image.size at inside
      omega
    · right
      have relative : (p - base).toNat = 816 + off := by
        rw [← address]
        exact routine_relative 816 off key.image.size base inside (by decide +kernel)
      omega
    · right
      have relative : (p - base).toNat = 992 + off := by
        rw [← address]
        exact routine_relative 992 off finish.image.size base inside (by decide +kernel)
      omega

private theorem local_hmac_only {base : Addr} {s : CPU} {r : Routine} {op : Op}
    (member : r ∈ localBodies)
    (fetched : r.fetch (decodeAt r) Op.width (routineAddress base r) s.pc s.mem.read8 = some op)
    (hit : linkedCode base s.pc) : HMACBody r := by
  let off := (s.pc - routineAddress base r).toNat
  have fits : off < r.image.size := by
    by_contra absent
    simp only [Routine.fetch, guard, show ¬(s.pc - routineAddress base r).toNat < r.image.size from absent,
      if_neg, if_false, failure, Option.bind_none, Bind.bind, Option.bind, reduceCtorEq] at fetched
  have address := address_reconstruct (routineAddress base r) s.pc
  have intervals := linked_intervals hit
  simp only [localBodies, List.mem_cons, List.mem_nil_iff, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact .entry
  · exact .key
  · exact .finish
  · have atPC : (s.pc - base).toNat = 304 + off := by
      rw [← address]
      exact routine_relative 304 off Crypto.HKDFSHA256.RISCV64.extract.image.size base fits (by decide +kernel)
    have bound : Crypto.HKDFSHA256.RISCV64.extract.image.size ≤ 512 := by decide +kernel
    omega
  · have atPC : (s.pc - base).toNat = 320 + off := by
      rw [← address]
      exact routine_relative 320 off Crypto.HKDFSHA256.RISCV64.expand.image.size base fits (by decide +kernel)
    have bound : Crypto.HKDFSHA256.RISCV64.expand.image.size ≤ 496 := by decide +kernel
    omega

private theorem EntrySailText.resume {base : Addr} {s : CPU} {P : Addr → Prop}
    (h : EntrySailText base s) (p : EntrySailPlacement base) (env : MemorySchedule P)
    (sha : ∀ q, (callerImage (shaAddress base)).Contains q → P q)
    (locals : ∀ q, hmacSailPaddedText base q → P q) (tick : Nat) :
    EntrySailText base (s.write (env.advance tick s)) := by
  have shaFits : codeEnd + 2 ≤ image.size := by decide +kernel
  have agrees (j : Nat) (hj : j < image.size) :=
    env.preserves tick s _ (sha _ (caller_region_contains_offset (callerImage (shaAddress base)) p.sha.noWrap j hj))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    exact (read8_of_cell _ (agrees j hj).symm).trans (h.shaLoaded j hj)
  · intro j hj
    have stable := agrees j hj
    change s.mem.cells (shaAddress base + BitVec.ofNat 64 j) =
      (env.advance tick s).cells (shaAddress base + BitVec.ofNat 64 j) at stable
    have previous := h.shaReadOnly j hj
    simp only [Arm64.Memory.perm] at previous
    simp only [memory_write, Arm64.Memory.perm, ← stable, previous]
  · exact ((canExec_cells_eq _ _ (shaAddress base) (codeEnd + 2) (fun j hj =>
      agrees j (Nat.lt_of_lt_of_le hj shaFits))).symm).trans h.shaExec
  · intro r family
    exact ((canExec_cells_eq _ _ _ _ (fun j hj =>
      env.preserves tick s _ (locals _ ⟨r, family, j, hj, rfl⟩))).symm).trans (h.localExec r family)
  · intro r family j
    have keep := env.preserves tick s _ (locals _ ⟨r, family, r.image.size + j.val,
      by have := j.isLt; omega, rfl⟩)
    exact (read8_of_cell _ keep.symm).trans (h.suffix r family j)

private theorem EntrySailText.step {base : Addr} {s out : CPU} {e : List Access}
    (h : EntrySailText base s) (step : ProgramStep base s e out) : EntrySailText base out := by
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

private theorem fetched_positive {r : Routine} {decoder : Nat → Option Op}
    {base pc : Addr} {read : Addr → BitVec 8} {op : Op}
    (fetched : r.fetch decoder Op.width base pc read = some op) : 0 < op.width := by
  let off := (pc - base).toNat
  by_cases inside : off < r.image.size
  · cases decoded : decoder off with
    | none => simp [Routine.fetch, show (pc - base).toNat = off from rfl, inside, decoded, guard] at fetched
    | some inst =>
      by_cases fit : 0 < inst.width ∧ off + inst.width ≤ r.image.size
      · let loaded := ∀ j < inst.width, read (pc + BitVec.ofNat 64 j) = r.image[off + j]!.toBitVec
        have source : ((if loaded then some () else none).bind fun _ => some inst) = some op := by
          simpa [Routine.fetch, show (pc - base).toNat = off from rfl, inside, decoded, fit, guard, loaded] using fetched
        by_cases readable : loaded
        · rw [if_pos readable] at source
          exact Option.some.inj source ▸ fit.1
        · rw [if_neg readable] at source
          contradiction
      · simp [Routine.fetch, show (pc - base).toNat = off from rfl, inside, decoded, guard, fit] at fetched
  · simp [Routine.fetch, show (pc - base).toNat = off from rfl, inside, guard] at fetched

theorem ScheduledExecution.entry_placed {base : Addr} {config : Machine} {scope : BorrowScope}
    {env : MemorySchedule scope.protected} {tick : Nat} {s out : CPU} {events : List (List Access)}
    (run : ScheduledExecution base env tick s events out)
    (board : ScalarBoard config) (code : EntrySailText base s) (placement : EntrySailPlacement base)
    (sha : ∀ p, (callerImage (shaAddress base)).Contains p → scope.protected p)
    (locals : ∀ p, hmacSailPaddedText base p → scope.protected p)
    (dataRAM : ∀ p, scope.protected p → 0x80000000 ≤ p.toNat ∧ p.toNat < 0x100000000)
    (owned : ∀ event ∈ events, ∀ a ∈ event, CallAccess scope (memoryEvent a))
    (fetches : ∀ event ∈ events, ∀ p n, .fetch p n ∈ event → ∀ j < n, linkedCode base (p + BitVec.ofNat 64 j)) :
    PlacedSchedule base config env tick s events out := by
  induction run with
  | nil tick s => exact .nil tick s
  | @cons tick s next out event tail head _ ih =>
    have current := code.resume placement env sha locals tick
    have future := ih (current.step head) (fun es he => owned es (List.mem_cons_of_mem _ he))
      (fun es he => fetches es (List.mem_cons_of_mem _ he))
    have grant (a : Access) (ha : a ∈ event) := owned event List.mem_cons_self a ha
    cases head with
    | @hmac r _ op member fetched allowed =>
      have positive := fetched_positive fetched
      have hit := fetches _ List.mem_cons_self s.pc op.width List.mem_cons_self 0 positive
      have family := local_hmac_only member fetched (by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using hit)
      exact .localStep member fetched allowed
        (localSailStep_of_linked_fetch
          (LocalDecodeCertificate.hmac_body family board fetched)
          (current.localExec r family) (placement.localImage r family) fetched allowed dataRAM grant) future
    | sha checked =>
      exact .sha checked (shaSailStep_of_linked_fetch board current.shaLoaded current.shaExec placement.sha
        placement.shaAligned checked dataRAM grant sha_certificate_at_accepted) future

end Crypto.HMACSHA256.RISCV64
