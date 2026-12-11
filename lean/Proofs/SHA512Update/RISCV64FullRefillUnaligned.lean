import Proofs.SHA512Update.RISCV64Opening
import Proofs.SHA512Update.RISCV64FullRefill
import Proofs.SHA512Update.RISCV64UnalignedReference
import Proofs.SHA512Update.RISCV64UnalignedTail

namespace Crypto.SHA512Update.RISCV64

open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (PublicFlow)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.SHA512Blocks.RISCV64.Caller (tailEnd tailReturned)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedPhase)

private theorem same_slow_start {base : Addr} {s t : CPU} {n : Nat}
    (left : FullRefill base s n) (right : FullRefill base t n)
    (same : PublicFlow refillKnown s t) :
    PublicFlow slowKnown (refillAligned s n) (refillAligned t n) := by
  obtain ⟨a, pcS⟩ := full_refill_route left
  obtain ⟨b, pcT⟩ := full_refill_route right
  refine ⟨?_, ?_⟩
  · rw [pcS, pcT, same.regs 9#5 (by decide)]
  · intro reg h
    simp only [slowKnown, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · exact a.stack.trans ((same.regs 2 (by decide)).trans b.stack.symm)
    · exact a.context.trans ((same.regs 8 (by decide)).trans b.context.symm)
    · exact a.source.trans ((congrArg (· + BitVec.ofNat 64 n) (same.regs 9#5 (by decide))).trans b.source.symm)
    · exact a.remaining.trans ((congrArg (· - BitVec.ofNat 64 n) (same.regs 18 (by decide))).trans b.remaining.symm)

theorem full_refill_slow_matched {base : Addr} {a b : BorrowScope} {entryS entryT s t : CPU}
    {refill rounds residual : Nat}
    (left : FullRefill base s refill) (right : FullRefill base t refill)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow refillKnown s t)
    (ls : ∀ i < rounds, SlowRound base (slowRounds (refillAligned s refill) i))
    (lt : ∀ i < rounds, SlowRound base (slowRounds (refillAligned t refill) i))
    (closeS : SlowFinish base entryS (slowRounds (refillAligned s refill) rounds) residual)
    (closeT : SlowFinish base entryT (slowRounds (refillAligned t refill) rounds) residual) :
    let outS := tailReturned (slowExit (slowRounds (refillAligned s refill) rounds)) residual
    let outT := tailReturned (slowExit (slowRounds (refillAligned t refill) rounds)) residual
    ∃ es, BorrowedSailTrace a.protected s es outS ∧ BorrowedSailTrace b.protected t es outT := by
  obtain ⟨_, fs, ft⟩ := full_refill_matched left right rs rt same
  obtain ⟨_, qs, qt, ready⟩ := slow_rounds_matched rounds ls lt (rs.preserved fs.permissions)
    (rt.preserved ft.permissions) (same_slow_start left right same)
  have hs := fs.append qs
  have ht := ft.append qt
  obtain ⟨_, es, et⟩ := slow_exit_matched closeS closeT
    (rs.preserved hs.permissions) (rt.preserved ht.permissions) ready
  exact ⟨_, hs.append es, ht.append et⟩

theorem full_refill_slow_returns {base : Addr} {scope : BorrowScope} {entry : CPU}
    {refill : Nat}
    (opening : Opening base entry)
    (ready : ScopedPermissions scope entry.mem)
    (plan : FullRefill base (described entry) refill)
    (rounds : ∀ i < ((refillAligned (described entry) refill).reg 18#5).toNat / 128,
      SlowRound base (slowRounds (refillAligned (described entry) refill) i))
    (scratch : SlowMemory (refillAligned (described entry) refill))
    (payload : ∀ i < ((refillAligned (described entry) refill).reg 18#5).toNat / 128, ∀ j : Fin 128,
      let r := refillAligned (described entry) refill
      OutsideSlow r (r.reg 9#5 + BitVec.ofNat 64 (128 * i) + BitVec.ofNat 64 j.val))
    (tail :
      let r := refillAligned (described entry) refill
      let length := (r.reg 18#5).toNat
      SlowFinish base entry (slowRounds r (length / 128)) (length % 128)) :
    let r := refillAligned (described entry) refill
    let length := (r.reg 18#5).toNat
    let stop := slowRounds r (length / 128)
    let n := length % 128
    let out := tailReturned (slowExit stop) n
    BorrowedPhase scope.protected entry out ∧ ReturnResult entry (tailEnd (slowExit stop) n) out ∧
      SlowRoundsEffect r stop (length / 128) ∧
      (∀ i : Fin n, out.mem.read8 (stop.reg 8#5 + 72#64 + BitVec.ofNat 64 i.val) =
        stop.mem.read8 (stop.reg 9#5 + BitVec.ofNat 64 i.val)) ∧
      (∀ p, n ≤ (p - (stop.reg 8#5 + 72#64)).toNat → out.mem.cells p = stop.mem.cells p) := by
  let r := refillAligned (described entry) refill
  let count := (r.reg 18#5).toNat / 128
  obtain ⟨front, _⟩ := described_replays (scope := scope) opening
  obtain ⟨_, raw⟩ := front ready
  have start := BorrowedSailTrace.fromPoly raw
  have permitted := ready.preserved start.permissions
  have same : PublicFlow refillKnown (described entry) (described entry) := ⟨rfl, fun _ _ => rfl⟩
  obtain ⟨_, run, _⟩ := full_refill_slow_matched plan plan permitted permitted same rounds rounds tail tail
  obtain ⟨_, abi, bytes, outside⟩ := slow_exit_returns (scope := scope) tail
  exact ⟨⟨_, start.append run⟩, abi, slow_rounds_effect count rounds scratch payload, bytes, outside⟩

end Crypto.SHA512Update.RISCV64
