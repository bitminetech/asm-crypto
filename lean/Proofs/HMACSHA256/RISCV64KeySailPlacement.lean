import Proofs.HMACSHA256.RISCV64KeySchedule
import Models.HMACKeyProfiles
import Proofs.HMACSHA256.RISCV64SailText
import Proofs.HMACSHA256.RISCV64SailObserved
import Proofs.RISCV64.SailAcceptedOffsets

namespace Crypto.HMACSHA256.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort Crypto.Baseline
open Crypto.ARM64.Imported (address_reconstruct caller_region_contains_offset allPerm_true_iff canExec_cells_eq read8_of_cell)

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

private theorem key_fetch_bytes : key.image.size + 2 = 170 := by decide +kernel

structure KeySailCode (base : Addr) (s : CPU) : Prop where
  shaLoaded : ImageLoaded (shaAddress base) s.mem
  shaReadOnly : ImageReadOnly (shaAddress base) s.mem
  shaExec : s.mem.canExec (shaAddress base) (codeEnd + 2) = true
  keyExec : s.mem.canExec (routineAddress base key) (key.image.size + 2) = true
  keySuffix : ∀ j : Fin 2, s.mem.read8 (routineAddress base key + BitVec.ofNat 64 (key.image.size + j.val)) =
    KeyProfile.riscvReturnFetchSuffix[j.val]!.toBitVec

structure KeySailPlacement (base : Addr) : Prop where
  sha : RAMWindow (shaAddress base) image.size
  shaAligned : (shaAddress base).toNat % 8 = 0
  helper : RAMWindow (routineAddress base key) (key.image.size + 2)

theorem KeySailPlacement.sha_valid {base : Addr} (p : KeySailPlacement base) :
    (callerImage (shaAddress base)).Valid := p.sha.noWrap

private theorem inside_sha {base : Addr} (placement : KeySailPlacement base) (j : Nat) (h : j < image.size) :
    keySailText base (shaAddress base + BitVec.ofNat 64 j) :=
  .inl (caller_region_contains_offset _ placement.sha_valid j h)

private theorem inside_key {base : Addr} (j : Nat) (h : j < key.image.size + 2) :
    keySailText base (routineAddress base key + BitVec.ofNat 64 j) :=
  .inr ⟨j, key_fetch_bytes ▸ h, rfl⟩

private theorem KeySailCode.resume {base : Addr} {s : CPU} {scope : BorrowScope}
    (h : KeySailCode base s) (p : KeySailPlacement base) (env : MemorySchedule scope.protected)
    (protect : ∀ p, keySailText base p → scope.protected p) (tick : Nat) :
    KeySailCode base (s.write (env.advance tick s)) := by
  have agrees (j : Nat) (hj : j < image.size) :=
    env.preserves tick s _ (protect _ (inside_sha p j hj))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    exact (read8_of_cell _ (agrees j hj).symm).trans (h.shaLoaded j hj)
  · intro j hj
    have stable := agrees j hj
    have previous := h.shaReadOnly j hj
    simp only [Arm64.Memory.perm] at previous
    simp only [memory_write, Arm64.Memory.perm, ← stable, previous]
  · exact ((canExec_cells_eq _ _ (shaAddress base) (codeEnd + 2) (fun j hj =>
      agrees j (Nat.lt_of_lt_of_le hj (by decide +kernel)))).symm).trans h.shaExec
  · exact ((canExec_cells_eq _ _ _ _ (fun j hj =>
      env.preserves tick s _ (protect _ (inside_key j hj)))).symm).trans h.keyExec
  · intro j
    have keep := env.preserves tick s _ (protect _ (inside_key (key.image.size + j.val) (by have := j.isLt; omega)))
    exact (read8_of_cell _ keep.symm).trans (h.keySuffix j)

private theorem KeySailCode.step {base : Addr} {s out : CPU} {e : List Access}
    (h : KeySailCode base s) (step : ProgramStep base s e out) : KeySailCode base out := by
  refine ⟨?_, ?_, (allPerm_eq_of_perm step.perm _ _ _).trans h.shaExec,
    (allPerm_eq_of_perm step.perm _ _ _).trans h.keyExec, ?_⟩
  · intro j hj
    exact (read8_of_cell _ (step.protected _ (h.shaReadOnly j hj))).trans (h.shaLoaded j hj)
  · intro j hj
    change ((out.mem.perm _).w && !(out.mem.perm _).x) = false
    rw [step.perm]
    exact h.shaReadOnly j hj
  · intro j
    have bit := (allPerm_true_iff s.mem (·.x) (routineAddress base key) (key.image.size + 2)).mp
      h.keyExec (key.image.size + j.val) (by have := j.isLt; omega)
    let addr := routineAddress base key + BitVec.ofNat 64 (key.image.size + j.val)
    have readonly : ((s.mem.perm addr).w && !(s.mem.perm addr).x) = false := by
      change ((s.mem.perm _).w && !_) = false
      rw [bit]
      simp
    exact (read8_of_cell _ (step.protected _ readonly)).trans (h.keySuffix j)

private theorem sha_offset_bound : image.size ≤ 2912 := by decide +kernel

private theorem sha_relative {base p : Addr} (placement : KeySailPlacement base)
    (hit : (callerImage (shaAddress base)).Contains p) :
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
  have bound := sha_offset_bound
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

private theorem local_key_only {base : Addr} {s : CPU} {r : Routine} {op : Op}
    (placement : KeySailPlacement base) (member : r ∈ localBodies)
    (fetched : r.fetch (decodeAt r) Op.width (routineAddress base r) s.pc s.mem.read8 = some op)
    (atText : keySailText base s.pc) : r = key := by
  let delta := (s.pc - routineAddress base r).toNat
  have fits : delta < r.image.size := by
    by_contra absent
    simp only [Routine.fetch, guard, show ¬(s.pc - routineAddress base r).toNat < r.image.size from absent, if_neg, if_false, failure, Option.bind_none, Bind.bind, Option.bind, reduceCtorEq] at fetched
  have atAddr := address_reconstruct (routineAddress base r) s.pc
  have keyOnly (k : Nat) (within : k < 170) (pc : s.pc = routineAddress base key + BitVec.ofNat 64 k) :
      (s.pc - base).toNat = 816 + k := by
    rw [pc]
    exact routine_relative 816 k 170 base within (by decide)
  simp only [localBodies, List.mem_cons, List.mem_nil_iff, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · have offset : (s.pc - base).toNat = 0 + delta := by
      rw [← atAddr]
      exact routine_relative 0 delta entry.image.size base fits (by decide +kernel)
    rcases atText with sha | ⟨k, within, pc⟩
    · have := sha_relative placement sha
      have size : entry.image.size < 816 := by decide +kernel
      omega
    · have := keyOnly k within pc
      have size : entry.image.size < 816 := by decide +kernel
      omega
  · rfl
  · have offset : (s.pc - base).toNat = 992 + delta := by
      rw [← atAddr]
      exact routine_relative 992 delta finish.image.size base fits (by decide +kernel)
    rcases atText with sha | ⟨k, within, pc⟩
    · have := sha_relative placement sha
      have size : finish.image.size < 4096 := by decide +kernel
      omega
    · have := keyOnly k within pc
      omega
  · have offset : (s.pc - base).toNat = 304 + delta := by
      rw [← atAddr]
      exact routine_relative 304 delta Crypto.HKDFSHA256.RISCV64.extract.image.size base fits (by decide +kernel)
    rcases atText with sha | ⟨k, within, pc⟩
    · have := sha_relative placement sha
      have size : Crypto.HKDFSHA256.RISCV64.extract.image.size < 512 := by decide +kernel
      omega
    · have := keyOnly k within pc
      have size : Crypto.HKDFSHA256.RISCV64.extract.image.size ≤ 512 := by decide +kernel
      omega
  · have offset : (s.pc - base).toNat = 320 + delta := by
      rw [← atAddr]
      exact routine_relative 320 delta Crypto.HKDFSHA256.RISCV64.expand.image.size base fits (by decide +kernel)
    rcases atText with sha | ⟨k, within, pc⟩
    · have := sha_relative placement sha
      have size : Crypto.HKDFSHA256.RISCV64.expand.image.size < 496 := by decide +kernel
      omega
    · have := keyOnly k within pc
      have size : Crypto.HKDFSHA256.RISCV64.expand.image.size ≤ 496 := by decide +kernel
      omega

theorem ScheduledExecution.key_placed {base : Addr} {config : Machine} {scope : BorrowScope}
    {env : MemorySchedule scope.protected} {tick : Nat} {s out : CPU} {events : List (List Access)}
    (run : ScheduledExecution base env tick s events out)
    (board : ScalarBoard config) (code : KeySailCode base s) (placement : KeySailPlacement base)
    (protect : ∀ p, keySailText base p → scope.protected p)
    (dataRAM : ∀ p, scope.protected p → 0x80000000 ≤ p.toNat ∧ p.toNat < 0x100000000)
    (owned : KeyOwned base scope events) :
    PlacedSchedule base config env tick s events out := by
  induction run with
  | nil tick s => exact .nil tick s
  | @cons tick s next out event tail head _ ih =>
    have current := code.resume placement env protect tick
    have future := ih (current.step head) (fun es he => owned es (List.mem_cons_of_mem _ he))
    have grant (a : Access) (ha : a ∈ event) := owned event List.mem_cons_self a ha
    cases head with
    | @hmac r _ op member fetched allowed =>
      have address : keySailText base s.pc := (grant (.fetch s.pc op.width) List.mem_cons_self).2
      have only := local_key_only placement member fetched address
      subst r
      exact .localStep member fetched allowed
        (localSailStep_of_linked_fetch
          (LocalDecodeCertificate.hmac_body .key board fetched)
          current.keyExec placement.helper fetched allowed dataRAM (fun a h => (grant a h).1)) future
    | sha checked =>
      exact .sha checked (shaSailStep_of_linked_fetch board current.shaLoaded current.shaExec placement.sha
        placement.shaAligned checked dataRAM (fun a h => (grant a h).1) sha_certificate_at_accepted) future

end Crypto.HMACSHA256.RISCV64
