import Proofs.SHA512Update.ARM64UnalignedResult
import Proofs.SHA512Update.ARM64FreshReference
import Proofs.SHA512Update.ARM64Ambient

namespace Crypto.SHA512Update.ARM64

open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Block (Word)
open Crypto.Reference.SHA512Update (updateByteList ethLibChain)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions read64_eq_of_cells)
open Crypto.ARM64.Imported (BorrowEnvironment CPUProjection SameCellsOn caller_region_contains_offset read8_of_cell)
open Crypto.SHA512Final.ARM64 (FramedSchedule)
open Crypto.ChaCha20 (readBytes)
open Crypto.SHA512Blocks.ARM64.Caller (OrdinaryABI)

structure SerialResult (base : Word) (entry out : Arm64.State) (message : ByteList) (extent : Nat)
    (fit : (readInput entry.mem (entry.readReg64 .x0)).count.toNat + message.bytes.size < 2^64) : Prop where
  abi : OrdinaryABI entry out
  state : StateMatches out.mem (entry.readReg64 .x0)
    (updateByteList (readInput entry.mem (entry.readReg64 .x0)) message fit).2
  ethereum : (readInput out.mem (entry.readReg64 .x0)).chain =
    ethLibChain (readInput entry.mem (entry.readReg64 .x0)) message.bytes.data
  frame : ∀ p, ¬ (updateScope base entry extent).exclusive p → out.mem.cells p = entry.mem.cells p

set_option maxRecDepth 4096 in
theorem CallerMemory.serial_result {base : Word} {entry : Arm64.State} {message : ByteList} {extent : Nat}
    (caller : CallerMemory base entry message extent)
    (permissions : ScopedPermissions (updateScope base entry extent) entry.mem)
    (fit : (readInput entry.mem (entry.readReg64 .x0)).count.toNat + message.bytes.size < 2^64) :
    ∃ out events, LinkedReplay entry events out ∧ SerialResult base entry out message extent fit := by
  by_cases short : (fill entry).toNat + (messageCount entry).toNat < 128
  · have small : (oldCount entry).toNat % 128 + message.bytes.size < 128 := by
      rwa [fill_size, caller.payload_count] at short
    obtain ⟨⟨events, path⟩, abi, state, digest, _⟩ := caller.short_update small fit
    exact ⟨_, events, path, abi, state, digest, fun p away => path.frame_outside_exclusive permissions p away⟩
  have complete := Nat.le_of_not_gt short
  by_cases empty : fill entry = 0#64
  · have nonzero : messageCount entry >>> 7 ≠ 0#64 := by
      intro zero
      have hz := congrArg BitVec.toNat zero
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at hz
      change (messageCount entry).toNat / 128 = 0 at hz
      rw [empty] at complete
      change 0 + (messageCount entry).toNat ≥ 128 at complete
      omega
    obtain ⟨⟨events, path⟩, abi, state, digest, frame⟩ := caller.fresh_update permissions empty nonzero fit
    exact ⟨_, events, path, abi, state, digest, frame⟩
  by_cases aligned : (refillAlignedState entry (refillCount entry)).readReg64 .x20 &&& 7#64 = 0#64
  · by_cases noBlocks : refillDirectCount entry = 0#64
    · obtain ⟨⟨events, path⟩, abi, state, digest, frame⟩ :=
        caller.aligned_refill_short_update permissions empty complete aligned noBlocks fit
      exact ⟨_, events, path, abi, state, digest, frame⟩
    · obtain ⟨⟨events, path⟩, abi, state, digest, frame⟩ :=
        caller.aligned_refill_direct_update permissions empty complete aligned noBlocks fit
      exact ⟨_, events, path, abi, state, digest, frame⟩
  · obtain ⟨⟨events, path⟩, abi, state, digest, frame⟩ :=
      caller.unaligned_refill_update permissions empty complete aligned fit
    exact ⟨_, events, path, abi, state, digest, frame⟩

theorem readInput_matches_cells (s : Arm64.State) (a b : Arm64.Memory)
    (valid : (initialContext s).Valid)
    (cells : ∀ p, (initialContext s).Contains p → a.cells p = b.cells p) :
    StateMatches a (s.readReg64 .x0) (readInput b (s.readReg64 .x0)) := by
  let ctx := s.readReg64 .x0
  have byte (i : Nat) (fit : i < 200) :
      a.cells (ctx + BitVec.ofNat 64 i) = b.cells (ctx + BitVec.ofNat 64 i) :=
    cells _ (caller_region_contains_offset _ valid i fit)
  have words : (readInput a ctx).chain = (readInput b ctx).chain := by
    apply Crypto.Reference.SHA512Digest.stateWords_injective
    apply Vector.ext
    intro i hi
    let word : Fin 8 := ⟨i, hi⟩
    change (readInput a ctx).chain.words.get word = (readInput b ctx).chain.words.get word
    rw [read_chain_word, read_chain_word]
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact byte _ (by have := word.isLt; have := j.isLt; omega)
  have count : (readInput a ctx).count = (readInput b ctx).count := by
    change a.read64 (ctx + 64#64) = b.read64 (ctx + 64#64)
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 64 = 64#64 from rfl, ← BitVec.ofNat_add]
    exact byte _ (by have := j.isLt; omega)
  have tail : (readInput a ctx).tail.toArray = (readInput b ctx).tail.toArray := by
    apply Array.ext
    · rw [Vector.size_toArray, Vector.size_toArray]
      exact congrArg (fun n : Word => n.toNat % 128) count
    · intro i ha hb
      have short : i < 128 := by rw [Vector.size_toArray] at ha; omega
      apply UInt8.toBitVec_inj.mp
      change ((readBytes a (ctx + 72#64) ((readInput a ctx).count.toNat % 128)).toArray[i]'ha).toBitVec =
        ((readBytes b (ctx + 72#64) ((readInput b ctx).count.toNat % 128)).toArray[i]'hb).toBitVec
      simp only [readBytes, Vector.toArray_ofFn, Array.getElem_ofFn, UInt8.toBitVec_ofBitVec]
      rw [BitVec.add_assoc, ← show BitVec.ofNat 64 72 = 72#64 from rfl, ← BitVec.ofNat_add]
      exact read8_of_cell _ (byte (72 + i) (by omega))
  exact ⟨words, count, tail⟩

theorem CallerMemory.scheduled_result {base : Word} {entry : Arm64.State} {message : ByteList} {extent : Nat}
    (caller : CallerMemory base entry message extent)
    (permissions : ScopedPermissions (updateScope base entry extent) entry.mem)
    (fit : (readInput entry.mem (entry.readReg64 .x0)).count.toNat + message.bytes.size < 2^64)
    (env : BorrowEnvironment (updateScope base entry extent) (fun _ => True))
    (tick : Nat) (actual : Arm64.State)
    (registers : CPUProjection entry = CPUProjection actual)
    (memory : SameCellsOn (updateScope base entry extent).protected entry.mem actual.mem) :
    let ctx := entry.readReg64 .x0
    let input := readInput entry.mem ctx
    ∃ final events,
      (∀ fpcr, FramedSchedule env tick ⟨actual, fpcr⟩ events ⟨final, fpcr⟩) ∧
      OrdinaryABI actual final ∧ StateMatches final.mem ctx (updateByteList input message fit).2 ∧
      (readInput final.mem ctx).chain = ethLibChain input message.bytes.data ∧
      (∀ p, (updateScope base entry extent).shared p → ¬ (updateScope base entry extent).exclusive p →
        final.mem.cells p = actual.mem.cells p) := by
  obtain ⟨out, events, path, serial⟩ := caller.serial_result permissions fit
  obtain ⟨final, schedule, _, cells, abi, shared⟩ :=
    native_schedule path permissions env tick actual registers memory serial.abi
  have copy := readInput_matches_cells entry final.mem out.mem caller.contextValid
    (fun p h => (cells p (.inr (.inl h))).symm)
  exact ⟨final, events, schedule, abi, ⟨copy.chain.trans serial.state.chain, copy.count.trans serial.state.count,
    copy.tail.trans serial.state.tail⟩, copy.chain.trans serial.ethereum, shared⟩

end Crypto.SHA512Update.ARM64
