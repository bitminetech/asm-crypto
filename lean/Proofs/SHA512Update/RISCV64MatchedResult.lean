import Proofs.SHA512Update.RISCV64PublicTiming
import Proofs.SHA512Update.RISCV64Result

namespace Crypto.SHA512Update.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.Reference.SHA512Update (updateByteList ethLibChain)
open Crypto.SHA512Update.ARM64 (readInput StateMatches)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace)

structure UpdateOutcome (s out : CPU) (message : Crypto.Reference.ByteList)
    (fit : (readInput s.mem (s.reg 10#5)).count.toNat + message.bytes.size < 2^64) : Prop where
  abi : CallerABI s out
  state : StateMatches out.mem (s.reg 10#5) (updateByteList (readInput s.mem (s.reg 10#5)) message fit).2
  ethereum : (readInput out.mem (s.reg 10#5)).chain = ethLibChain (readInput s.mem (s.reg 10#5)) message.bytes.data

private theorem returnABI {s stage out : CPU} (h : ReturnResult s stage out) : CallerABI s out :=
  ⟨h.pc, h.stack, h.status, h.saved⟩

theorem serial_outcome {base s m extent}
    (call : CallerMemory base s m extent)
    (fit : (readInput s.mem (s.reg 10#5)).count.toNat + m.bytes.size < 2^64) :
    ∃ (events : List (List Access)) (out : CPU), BorrowedSailTrace (updateScope base s extent).protected s events out ∧
      UpdateOutcome s out m fit := by
  obtain ⟨stage, out, ⟨events, path⟩, abi, state, ethereum, _⟩ := call.serial_result fit
  exact ⟨events, out, path, ⟨returnABI abi, state, ethereum⟩⟩

/-- The same actual Sail trace yields the functional and ABI result on each side. -/
theorem serial_matched_outcomes {base s t m n ex ey}
    (left : CallerMemory base s m ex) (right : CallerMemory base t n ey) (pub : PublicEntry s t)
    (fitS : (readInput s.mem (s.reg 10#5)).count.toNat + m.bytes.size < 2^64)
    (fitT : (readInput t.mem (t.reg 10#5)).count.toNat + n.bytes.size < 2^64) :
    ∃ events outS outT,
      BorrowedSailTrace (updateScope base s ex).protected s events outS ∧
      BorrowedSailTrace (updateScope base t ey).protected t events outT ∧
      UpdateOutcome s outS m fitS ∧ UpdateOutcome t outT n fitT := by
  by_cases fresh : fill s = 0#64
  · have freshT : fill t = 0#64 := pub.filled ▸ fresh
    have count : freshCount s = freshCount t := by simp only [freshCount, pub.length]
    by_cases short : freshCount s = 0#64
    · obtain ⟨events, pathS, pathT, _⟩ := fresh_short_matched left right pub fresh short
      obtain ⟨_, abiS, stateS, ethS, _⟩ := left.fresh_short_result fresh short fitS
      obtain ⟨_, abiT, stateT, ethT, _⟩ := right.fresh_short_result freshT (by change freshCount t = 0#64; rw [← count]; exact short) fitT
      exact ⟨events, _, _, pathS, pathT, ⟨returnABI abiS, stateS, ethS⟩, ⟨returnABI abiT, stateT, ethT⟩⟩
    · obtain ⟨events, pathS, pathT, _⟩ := fresh_direct_matched left right pub fresh short
      obtain ⟨_, abiS, stateS, ethS, _⟩ := left.fresh_direct_result fresh short fitS
      obtain ⟨_, abiT, stateT, ethT, _⟩ := right.fresh_direct_result freshT (by rw [← count]; exact short) fitT
      exact ⟨events, _, _, pathS, pathT, ⟨returnABI abiS, stateS, ethS⟩, ⟨returnABI abiT, stateT, ethT⟩⟩
  · have activeT : fill t ≠ 0#64 := pub.filled ▸ fresh
    have lengths : (fill s).toNat + m.bytes.size = (fill t).toNat + n.bytes.size := by
      rw [pub.filled, pub.messageBytes left right]
    by_cases short : (fill s).toNat + m.bytes.size < 128
    · obtain ⟨events, pathS, pathT, _⟩ := partial_refill_matched left right pub fresh short
      obtain ⟨_, abiS, stateS, ethS, _⟩ := left.partial_refill_result fresh short fitS
      obtain ⟨_, abiT, stateT, ethT, _⟩ := right.partial_refill_result activeT (lengths ▸ short) fitT
      exact ⟨events, _, _, pathS, pathT, ⟨returnABI abiS, stateS, ethS⟩, ⟨returnABI abiT, stateT, ethT⟩⟩
    · have enough := Nat.le_of_not_gt short
      have enoughT : 128 ≤ (fill t).toNat + n.bytes.size := lengths ▸ enough
      have alignment := congrArg (· &&& 7#64) (pub.payload left right (pub.refillLength left right))
      dsimp only at alignment
      by_cases aligned : (s.reg 11#5 + BitVec.ofNat 64 (m.offset + refillCount s)) &&& 7#64 = 0#64
      · obtain ⟨events, pathS, pathT, _⟩ := aligned_refill_matched left right pub fresh enough aligned fitS fitT
        obtain ⟨_, abiS, stateS, ethS, _⟩ := left.aligned_result fresh enough aligned fitS
        obtain ⟨_, abiT, stateT, ethT, _⟩ := right.aligned_result activeT enoughT (by rw [← alignment]; exact aligned) fitT
        exact ⟨events, _, _, pathS, pathT, ⟨returnABI abiS, stateS, ethS⟩, ⟨returnABI abiT, stateT, ethT⟩⟩
      · obtain ⟨events, pathS, pathT, _⟩ := unaligned_refill_matched left right pub fresh enough aligned fitS fitT
        obtain ⟨_, abiS, stateS, ethS, _⟩ := left.unaligned_result fresh enough aligned fitS
        obtain ⟨_, abiT, stateT, ethT, _⟩ := right.unaligned_result activeT enoughT (by rw [← alignment]; exact aligned) fitT
        exact ⟨events, _, _, pathS, pathT, ⟨returnABI abiS, stateS, ethS⟩, ⟨returnABI abiT, stateT, ethT⟩⟩

end Crypto.SHA512Update.RISCV64
