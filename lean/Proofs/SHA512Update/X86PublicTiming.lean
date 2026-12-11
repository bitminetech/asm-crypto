import Proofs.SHA512Update.X86PublicRefill

namespace Crypto.SHA512Update.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64 (updateCountWord updateLengthWord)
open Crypto.SHA512Blocks.X86_64.Caller (LinkedSchedule)
open Crypto.X86_64 (Environment)

theorem serial_matched {root a b s t m n ex ey}
    (left : CallerMemory (root + 176#64) a s m ex) (right : CallerMemory (root + 176#64) b t n ey)
    (pub : PublicEntry s t) :
    ∃ events outS outT, UpdateReplay root a s events outS ∧ UpdateReplay root b t events outT := by
  by_cases empty : updateCountWord s &&& 127#64 = 0#64
  · by_cases short : updateLengthWord s >>> 7 = 0#64
    · obtain ⟨events, ls, lt, _⟩ := fresh_short_matched left right pub empty short
      exact ⟨events, _, _, ls, lt⟩
    · obtain ⟨events, ls, lt, _⟩ := fresh_direct_matched left right pub empty short
      exact ⟨events, _, _, ls, lt⟩
  · by_cases smaller : fillCount s + (updateLengthWord s).toNat < 128
    · obtain ⟨events, ls, lt, _⟩ := partial_refill_matched left right pub empty smaller
      exact ⟨events, _, _, ls, lt⟩
    · have enough := Nat.le_of_not_gt smaller
      by_cases aligned : ((afterSkip s).regs.get .rbp + BitVec.ofNat 64 (refillCount s)) &&& 7#64 = 0#64
      · obtain ⟨events, outS, outT, ls, lt, _, _⟩ := aligned_refill_matched left right pub empty enough aligned
        exact ⟨events, outS, outT, ls, lt⟩
      · obtain ⟨events, ls, lt, _⟩ := unaligned_refill_matched left right pub empty enough aligned
        exact ⟨events, _, _, ls, lt⟩

theorem scheduled_matched {base a b s t m n ex ey}
    (left : CallerMemory base a s m ex) (right : CallerMemory base b t n ey) (pub : PublicEntry s t)
    (envS : Environment (updateScope base s ex)) (envT : Environment (updateScope base t ey))
    (tickS tickT : Nat) (memS memT : Mem)
    (heldS : KeepsBorrowed (updateScope base s ex) s.mem.read memS.read)
    (heldT : KeepsBorrowed (updateScope base t ey) t.mem.read memT.read) :
    ∃ events outS outT, LinkedSchedule (base - 176#64) a envS tickS {s with mem := memS} events outS ∧
      LinkedSchedule (base - 176#64) b envT tickT {t with mem := memT} events outT := by
  have l : CallerMemory ((base - 176#64) + 176#64) a s m ex := by
    rw [BitVec.sub_add_cancel]
    exact left
  have r : CallerMemory ((base - 176#64) + 176#64) b t n ey := by
    rw [BitVec.sub_add_cancel]
    exact right
  obtain ⟨events, _, _, ls, lt⟩ := serial_matched l r pub
  obtain ⟨_, xs, _, _⟩ := native_schedule ls left.scopeRights left.fetch_scope envS tickS memS heldS
  obtain ⟨_, xt, _, _⟩ := native_schedule lt right.scopeRights right.fetch_scope envT tickT memT heldT
  exact ⟨events, _, _, xs, xt⟩

end Crypto.SHA512Update.X86_64
