import Proofs.KzgRootsOfUnity.RISCVPairedTail
import Proofs.KzgRootsOfUnity.RISCVSchedule

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.RISCV64

open Crypto.Baseline (CallAccess)
open Crypto.RISCV64 (Addr CPU BorrowAgreement memoryEvent)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.Keccak256 (byteLength)

theorem paired_replay {base : Addr} {s t : CPU} {order : Nat}
    (a : Invocation base s order) (b : Invocation base t order)
    (stack : s.reg 2#5 = t.reg 2#5) (table : s.reg 10#5 = t.reg 10#5) :
    ∃ u v events, LinkedReplay base s events u ∧ LinkedReplay base t events v := by
  obtain ⟨k, lo, hi, rfl⟩ := a.validOrder
  have two : 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) lo
  have fits : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide : 0 < 2) hi
  obtain ⟨ga, setupA⟩ := setup a lo hi
  obtain ⟨gb, setupB⟩ := setup b lo hi
  obtain ⟨_, prefixA, prefixB⟩ := setup_paired a b setupA setupB stack
  obtain ⟨ra, answerA, powerA⟩ := root_value_segment a setupA
  obtain ⟨rb, answerB, powerB⟩ := root_value_segment b setupB
  obtain ⟨_, rootA, rootB⟩ := power_paired powerA powerB stack
  obtain ⟨ia, firstA, beginA⟩ := first_value_segment a answerA two
  obtain ⟨ib, firstB, beginB⟩ := first_value_segment b answerB two
  rw [← table] at beginB
  obtain ⟨u, v, _, tailA, tailB⟩ := paired_tail a b firstA.loop_start firstB.loop_start stack table two fits
  exact ⟨u, v, _, ((prefixA.append rootA).append beginA).append tailA,
    ((prefixB.append rootB).append beginB).append tailB⟩

theorem schedule_replay {base : Addr} {s t : CPU} {order : Nat} (c : Invocation base s order)
    (env : Environment base s order) {events : List (List Crypto.RISCV64.Access)}
    (path : LinkedReplay base s events t) :
    ∃ out, LinkedSchedule base env.schedule 0 s events out ∧
      ∀ event ∈ events, ∀ a ∈ event, CallAccess (scope base s order) (memoryEvent a) := by
  have rights := path.borrowed_accesses c.permissions
  have code (r : Routine) (i : Nat) (inside : i < byteLength r.bytes) :
      (scope base s order).protected (r.address base + BitVec.ofNat 64 i) :=
    c.code_held _ ⟨r, i, by omega, rfl⟩
  obtain ⟨out, real, _⟩ := path.scheduled env.schedule 0 (BorrowAgreement.refl _ _)
    (fun event hit a member => within_scope (rights event hit a member)) code
  exact ⟨out, real, rights⟩

end Crypto.Kzg.RootsOfUnity.RISCV64
