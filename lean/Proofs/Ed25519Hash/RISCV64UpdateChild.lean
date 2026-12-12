import Proofs.Ed25519Hash.RISCV64InitChild
import Proofs.SHA512Update.RISCV64MatchedResult
import Proofs.SHA512Blocks.RISCV64Ambient

namespace Crypto.Ed25519.Hash.RISCV64

open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFpSqrt.ARM64.Restricted (view)
open Crypto.Reference (ByteList)
open Crypto.SHA512Update.RISCV64
open Crypto.SHA512Update.ARM64 (readInput)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace)

noncomputable def updateView (base : Addr) (s : CPU) (extent : Nat) : CPU :=
  view (updateScope base s extent) s

private theorem updateView_scope (base : Addr) (s : CPU) (extent : Nat) :
    updateScope base (updateView base s extent) extent = updateScope base s extent := rfl

theorem updateView_input (base : Addr) (s : CPU) (extent : Nat) :
    readInput (updateView base s extent).mem ((updateView base s extent).reg 10#5) =
      readInput s.mem (s.reg 10#5) :=
  restricted_input (updateScope base s extent) s.mem (s.reg 10#5)

private theorem sameUpdate (m : ByteList) {left right : Crypto.Reference.SHA512Final.Input}
    (same : left = right) (fitLeft : left.count.toNat + m.bytes.size < 2^64)
    (fitRight : right.count.toNat + m.bytes.size < 2^64) :
    (Crypto.Reference.SHA512Update.updateByteList left m fitLeft).2 =
      (Crypto.Reference.SHA512Update.updateByteList right m fitRight).2 := by
  cases same
  rfl

set_option maxHeartbeats 1500000 in
private theorem updateOutcome_lift {base : Addr} {s out : CPU} {extent : Nat} {m : ByteList}
    (fit : (readInput s.mem (s.reg 10#5)).count.toNat + m.bytes.size < 2^64)
    (fitIn : (readInput (updateView base s extent).mem ((updateView base s extent).reg 10#5)).count.toNat
      + m.bytes.size < 2^64)
    (result : UpdateOutcome (updateView base s extent) (view (updateScope base s extent) out) m fitIn) :
    UpdateOutcome s out m fit := by
  have originalIn := updateView_input base s extent
  have originalOut := restricted_input (updateScope base s extent) out.mem (s.reg 10#5)
  have abi : CallerABI s out := ⟨result.abi.pc, result.abi.stack, result.abi.status, result.abi.saved⟩
  refine ⟨abi, ?_, ?_⟩
  · obtain ⟨chain, count, tail⟩ := result.state
    have expected := sameUpdate m originalIn fitIn fit
    change Crypto.SHA512Update.ARM64.StateMatches out.mem (s.reg 10#5) _
    refine ⟨?_, ?_, ?_⟩
    · exact (congrArg (·.chain) originalOut).symm.trans (chain.trans (congrArg (·.chain) expected))
    · exact (congrArg (·.count) originalOut).symm.trans (count.trans (congrArg (·.count) expected))
    · exact (congrArg (·.tail.toArray) originalOut).symm.trans
        (tail.trans (congrArg (·.tail.toArray) expected))
  · change (readInput out.mem (s.reg 10#5)).chain = _
    exact (congrArg (·.chain) originalOut).symm.trans (result.ethereum.trans
      (congrArg (fun input => Crypto.Reference.SHA512Update.ethLibChain input m.bytes.data) originalIn))

theorem updateChild {base : Addr} {s : CPU} {m : ByteList} {extent : Nat} {outer : BorrowScope}
    (call : CallerMemory base (updateView base s extent) m extent)
    (subset : ∀ p, (updateScope base s extent).protected p → outer.protected p)
    (fit : (readInput s.mem (s.reg 10#5)).count.toNat + m.bytes.size < 2^64) :
    ∃ events out, BorrowedSailTrace outer.protected s events out ∧ UpdateOutcome s out m fit ∧
      ∀ p, ¬(updateScope base s extent).exclusive p → out.mem.cells p = s.mem.cells p := by
  have fitIn : (readInput (updateView base s extent).mem ((updateView base s extent).reg 10#5)).count.toNat
      + m.bytes.size < 2^64 := by rwa [updateView_input]
  obtain ⟨events, narrow, path, result⟩ := serial_outcome call fitIn
  rw [updateView_scope] at path
  obtain ⟨out, physical, same, frame⟩ := path.liftView subset
  rw [same] at result
  exact ⟨events, out, physical, updateOutcome_lift fit fitIn result, frame⟩

theorem updateChild_matched {base : Addr} {s t : CPU} {m n : ByteList} {ex ey : Nat} {a b : BorrowScope}
    (left : CallerMemory base (updateView base s ex) m ex)
    (right : CallerMemory base (updateView base t ey) n ey)
    (same : PublicEntry (updateView base s ex) (updateView base t ey))
    (subsetS : ∀ p, (updateScope base s ex).protected p → a.protected p)
    (subsetT : ∀ p, (updateScope base t ey).protected p → b.protected p)
    (fitS : (readInput s.mem (s.reg 10#5)).count.toNat + m.bytes.size < 2^64)
    (fitT : (readInput t.mem (t.reg 10#5)).count.toNat + n.bytes.size < 2^64) :
    ∃ events outS outT, BorrowedSailTrace a.protected s events outS ∧
      BorrowedSailTrace b.protected t events outT ∧ UpdateOutcome s outS m fitS ∧ UpdateOutcome t outT n fitT ∧
      (∀ p, ¬(updateScope base s ex).exclusive p → outS.mem.cells p = s.mem.cells p) ∧
      (∀ p, ¬(updateScope base t ey).exclusive p → outT.mem.cells p = t.mem.cells p) ∧
      events.length ≤ 20000 * m.bytes.size + 22000 ∧
      (∀ r, PlatformRegister r → outS.reg r = s.reg r) ∧
      (∀ r, PlatformRegister r → outT.reg r = t.reg r) := by
  have fitLeft : (readInput (updateView base s ex).mem ((updateView base s ex).reg 10#5)).count.toNat
      + m.bytes.size < 2^64 := by rwa [updateView_input]
  have fitRight : (readInput (updateView base t ey).mem ((updateView base t ey).reg 10#5)).count.toNat
      + n.bytes.size < 2^64 := by rwa [updateView_input]
  obtain ⟨events, narrowS, narrowT, ls, lt, valueS, valueT, bound, platS, platT⟩ :=
    serial_matched_outcomes left right same fitLeft fitRight
  rw [updateView_scope] at ls lt
  obtain ⟨outS, ls, sameS, frameS⟩ := ls.liftView subsetS
  obtain ⟨outT, lt, sameT, frameT⟩ := lt.liftView subsetT
  rw [sameS] at valueS
  rw [sameT] at valueT
  rw [sameS] at platS
  rw [sameT] at platT
  exact ⟨events, outS, outT, ls, lt, updateOutcome_lift fitS fitLeft valueS, updateOutcome_lift fitT fitRight valueT, frameS, frameT, bound, platS, platT⟩

end Crypto.Ed25519.Hash.RISCV64
