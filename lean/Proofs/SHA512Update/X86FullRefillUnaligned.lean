import Proofs.SHA512Update.X86FocusedReplay
import Proofs.SHA512Update.X86Direct
import Proofs.SHA512Update.X86RefillControl
import Proofs.SHA512Update.X86UnalignedReference
import Proofs.SHA512Update.X86UnalignedTail

namespace Crypto.SHA512Update.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Blocks.X86_64.Caller (RepairedUpdateAccess updateFetch tailCopied tailReturned skipRefill)

theorem full_refill_slow_matched {root a b s t entryS entryT refill rounds residual}
    (left : FullRefill root a s refill) (right : FullRefill root b t refill)
    (same : SlowPublic s t) (fill : s.regs.get .r13 = t.regs.get .r13)
    (ls : ∀ i < rounds, SlowRound root a (slowRounds (refillAligned s refill) i))
    (lt : ∀ i < rounds, SlowRound root b (slowRounds (refillAligned t refill) i))
    (closeS : SlowFinish root a entryS (slowRounds (refillAligned s refill) rounds) residual)
    (closeT : SlowFinish root b entryT (slowRounds (refillAligned t refill) rounds) residual) :
    let outS := tailReturned (slowExit (slowRounds (refillAligned s refill) rounds)) residual
    let outT := tailReturned (slowExit (slowRounds (refillAligned t refill) rounds)) residual
    ∃ events, UpdateReplay root a s events outS ∧ UpdateReplay root b t events outT := by
  obtain ⟨_, fs, ft, _, _, _⟩ := full_refill_matched left right same.source same.context same.stack fill
  obtain ⟨sfx, _⟩ := full_refill_route_effect left
  obtain ⟨tfx, _⟩ := full_refill_route_effect right
  have start : SlowPublic (refillAligned s refill) (refillAligned t refill) :=
    ⟨sfx.source.trans ((congrArg (· + BitVec.ofNat 64 refill) same.source).trans tfx.source.symm),
      sfx.context.trans (same.context.trans tfx.context.symm),
      sfx.stack.trans (same.stack.trans tfx.stack.symm)⟩
  obtain ⟨_, qs, qt, ready, _⟩ := slow_rounds_matched start rounds ls lt
  obtain ⟨_, es, et, _⟩ := slow_exit_matched closeS closeT ready
  exact ⟨_, fs.append (qs.append es), ft.append (qt.append et)⟩

abbrev refillStart (s : Cpu) := run skipRefill (described s)

theorem full_refill_slow_returns {root rights entry refill}
    (opening : Opening (root + 176#64) rights entry)
    (branch : RepairedUpdateAccess (root + 176#64) rights (described entry) skipRefill)
    (plan : FullRefill root rights (refillStart entry) refill)
    (rounds : ∀ i < ((refillAligned (refillStart entry) refill).regs.get .r12).toNat / 128,
      SlowRound root rights (slowRounds (refillAligned (refillStart entry) refill) i))
    (scratch : SlowMemory (refillAligned (refillStart entry) refill))
    (payload : ∀ i < ((refillAligned (refillStart entry) refill).regs.get .r12).toNat / 128, ∀ j : Fin 128,
      let r := refillAligned (refillStart entry) refill
      OutsideSlow r (r.regs.get .rbp + BitVec.ofNat 64 (128 * i) + BitVec.ofNat 64 j.val))
    (tail :
      let r := refillAligned (refillStart entry) refill
      let length := (r.regs.get .r12).toNat
      SlowFinish root rights entry (slowRounds r (length / 128)) (length % 128)) :
    let r := refillAligned (refillStart entry) refill
    let length := (r.regs.get .r12).toNat
    let stop := slowRounds r (length / 128)
    let n := length % 128
    let out := tailReturned (slowExit stop) n
    UpdatePath root rights entry out ∧ ReturnResult entry (tailCopied (slowExit stop) n) out ∧
      SlowRoundsEffect r stop (length / 128) ∧
      (∀ i : Fin n, out.mem.read (stop.regs.get .rbx + 72#64 + BitVec.ofNat 64 i.val) =
        stop.mem.read (stop.regs.get .rbp + BitVec.ofNat 64 i.val)) ∧
      (∀ p, n ≤ (p - (stop.regs.get .rbx + 72#64)).toNat → out.mem.read p = stop.mem.read p) := by
  let r := refillAligned (refillStart entry) refill
  let count := (r.regs.get .r12).toNat / 128
  obtain ⟨first, _⟩ := described_replays opening
  obtain ⟨_, front⟩ := update_linked first
  obtain ⟨_, enter, _, _⟩ := matchedFragment (updateFetch root) branch branch rfl
  have same : SlowPublic (refillStart entry) (refillStart entry) := ⟨rfl, rfl, rfl⟩
  obtain ⟨_, run, _⟩ := full_refill_slow_matched plan plan same rfl rounds rounds tail tail
  obtain ⟨abi, bytes, outside⟩ := slow_exit_returns tail
  exact ⟨⟨_, front.append (enter.append run)⟩, abi, slow_rounds_effect count rounds scratch payload, bytes, outside⟩

end Crypto.SHA512Update.X86_64
