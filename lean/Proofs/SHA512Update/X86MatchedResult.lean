import Proofs.SHA512Update.X86Result
import Proofs.SHA512Update.X86PublicTiming

namespace Crypto.SHA512Update.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64 (updateCountWord updateLengthWord)
open Crypto.SHA512Update.ARM64 (readInput StateMatches)
open Crypto.Reference.SHA512Update (updateByteList)
open Crypto.X86_64 (byteView)

structure MatchedUpdateResult (base : Val) (s : Cpu) (message : Crypto.Reference.ByteList)
    (extent : Nat)
    (fit : (readInput (byteView s.mem) (s.regs.get .rdi)).count.toNat + message.bytes.size < 2^64)
    (out : Cpu) : Prop where
  abi : ∃ staged, ReturnResult s staged out
  state : StateMatches (byteView out.mem) (s.regs.get .rdi)
    (updateByteList (readInput (byteView s.mem) (s.regs.get .rdi)) message fit).2
  frame : ∀ p, ¬ (updateScope base s extent).exclusive p → out.mem.read p = s.mem.read p

private theorem remaining_public {s t} (pub : PublicEntry s t) : refillRemaining s = refillRemaining t := by
  simp only [refillRemaining, pub.length, pub.refillLength]

set_option maxHeartbeats 1500000 in
theorem CallerMemory.matched_result {root a b s t m n ex ey}
    (left : CallerMemory (root + 176#64) a s m ex)
    (right : CallerMemory (root + 176#64) b t n ey)
    (pub : PublicEntry s t)
    (fitS : (readInput (byteView s.mem) (s.regs.get .rdi)).count.toNat + m.bytes.size < 2^64)
    (fitT : (readInput (byteView t.mem) (t.regs.get .rdi)).count.toNat + n.bytes.size < 2^64) :
    ∃ events outS outT, UpdateReplay root a s events outS ∧ UpdateReplay root b t events outT ∧
      MatchedUpdateResult (root + 176#64) s m ex fitS outS ∧
      MatchedUpdateResult (root + 176#64) t n ey fitT outT ∧
      events.length ≤ 13000 * m.bytes.size + 15000 := by
  have len := left.payload_count
  have refill : refillCount s ≤ m.bytes.size := by
    rw [← len]
    exact Nat.min_le_left _ _
  have residue : refillResidual s < 128 := Nat.mod_lt _ (by decide)
  have direct : (refillDirectCount s).toNat ≤ m.bytes.size := by
    rw [refillDirectCount_nat, refillRemaining_nat, len]
    omega
  by_cases empty : updateCountWord s &&& 127#64 = 0#64
  · have emptyT : updateCountWord t &&& 127#64 = 0#64 := pub.fill ▸ empty
    by_cases short : updateLengthWord s >>> 7 = 0#64
    · have shortT : updateLengthWord t >>> 7 = 0#64 := pub.length ▸ short
      obtain ⟨events, ls, lt, cost⟩ := fresh_short_matched left right pub empty short
      obtain ⟨_, abiS, stateS, _, frameS⟩ := left.fresh_short_update empty short fitS
      obtain ⟨_, abiT, stateT, _, frameT⟩ := right.fresh_short_update emptyT shortT fitT
      exact ⟨events, _, _, ls, lt, ⟨⟨_, abiS⟩, stateS, frameS⟩,
        ⟨⟨_, abiT⟩, stateT, frameT⟩, by omega⟩
    · have shortT : updateLengthWord t >>> 7 ≠ 0#64 := pub.length ▸ short
      obtain ⟨events, ls, lt, cost⟩ := fresh_direct_matched left right pub empty short
      obtain ⟨_, abiS, stateS, _, frameS⟩ := left.fresh_direct_update empty short fitS
      obtain ⟨_, abiT, stateT, _, frameT⟩ := right.fresh_direct_update emptyT shortT fitT
      have count : (freshBlockCount s).toNat ≤ m.bytes.size := by
        rw [freshBlockCount_nat, len]
        omega
      have residual : freshResidual s < 128 := Nat.mod_lt _ (by decide)
      exact ⟨events, _, _, ls, lt, ⟨⟨_, abiS⟩, stateS, frameS⟩,
        ⟨⟨_, abiT⟩, stateT, frameT⟩, by omega⟩
  · have activeT : updateCountWord t &&& 127#64 ≠ 0#64 := pub.fill ▸ empty
    by_cases small : fillCount s + (updateLengthWord s).toNat < 128
    · have smallT : fillCount t + (updateLengthWord t).toNat < 128 := by
        simpa only [fillCount, pub.fill, pub.length] using small
      obtain ⟨events, ls, lt, cost⟩ := partial_refill_matched left right pub empty small
      obtain ⟨_, abiS, stateS, _, frameS⟩ := left.partial_refill_update empty small fitS
      obtain ⟨_, abiT, stateT, _, frameT⟩ := right.partial_refill_update activeT smallT fitT
      exact ⟨events, _, _, ls, lt, ⟨⟨_, abiS⟩, stateS, frameS⟩,
        ⟨⟨_, abiT⟩, stateT, frameT⟩, by omega⟩
    · have enough := Nat.le_of_not_gt small
      have enoughT : 128 ≤ fillCount t + (updateLengthWord t).toNat := by
        simpa only [fillCount, pub.fill, pub.length] using enough
      obtain ⟨both, _⟩ := refill_public left right pub empty activeT
      have same : ((afterSkip s).regs.get .rbp + BitVec.ofNat 64 (refillCount s)) &&& 7#64 =
          ((afterSkip t).regs.get .rbp + BitVec.ofNat 64 (refillCount t)) &&& 7#64 := by
        rw [both.source, pub.refillLength]
      by_cases aligned : ((afterSkip s).regs.get .rbp + BitVec.ofNat 64 (refillCount s)) &&& 7#64 = 0#64
      · obtain ⟨events, _, _, ls, lt, cost, shape⟩ := aligned_refill_matched left right pub empty enough aligned
        have lsResult := left.aligned_refill_update empty enough aligned fitS
        have ltResult := right.aligned_refill_update activeT enoughT (same ▸ aligned) fitT
        have eq : refillDirectCount s = refillDirectCount t :=
          congrArg (fun x : Val => x >>> (7 : Nat)) (remaining_public pub)
        by_cases zero : refillDirectCount s = 0#64
        · rw [if_pos zero] at shape
          rw [shape.1] at ls
          rw [shape.2] at lt
          simp only [if_pos zero] at lsResult
          simp only [if_pos (eq ▸ zero)] at ltResult
          obtain ⟨_, abiS, stateS, _, frameS⟩ := lsResult
          obtain ⟨_, abiT, stateT, _, frameT⟩ := ltResult
          exact ⟨events, _, _, ls, lt, ⟨⟨_, abiS⟩, stateS, frameS⟩,
            ⟨⟨_, abiT⟩, stateT, frameT⟩, by omega⟩
        · rw [if_neg zero] at shape
          rw [shape.1] at ls
          rw [shape.2] at lt
          simp only [if_neg zero] at lsResult
          simp only [if_neg (eq ▸ zero)] at ltResult
          obtain ⟨_, abiS, stateS, _, frameS⟩ := lsResult
          obtain ⟨_, abiT, stateT, _, frameT⟩ := ltResult
          exact ⟨events, _, _, ls, lt, ⟨⟨_, abiS⟩, stateS, frameS⟩,
            ⟨⟨_, abiT⟩, stateT, frameT⟩, by omega⟩
      · obtain ⟨events, ls, lt, cost⟩ := unaligned_refill_matched left right pub empty enough aligned
        obtain ⟨_, abiS, stateS, _, frameS⟩ := left.unaligned_refill_update empty enough aligned fitS
        obtain ⟨_, abiT, stateT, _, frameT⟩ := right.unaligned_refill_update activeT enoughT (same ▸ aligned) fitT
        exact ⟨events, _, _, ls, lt, ⟨⟨_, abiS⟩, stateS, frameS⟩,
          ⟨⟨_, abiT⟩, stateT, frameT⟩, by omega⟩

end Crypto.SHA512Update.X86_64
