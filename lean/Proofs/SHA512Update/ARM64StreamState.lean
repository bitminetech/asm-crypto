import Proofs.SHA512Update.ARM64RefillAdmission
import Proofs.SHA512Update.PortableLayout

namespace Crypto.SHA512Update.ARM64

open Crypto.Reference.SHA512Block (Word)
open Crypto.Reference.SHA512Final (Input)
open Crypto.Reference.SHA512Update (update pending chain tail ethLibChain seeded_chain_agrees)
open Crypto.Reference.SHA512Blocks (readState compressBlocks readBlocks)
open Crypto.ChaCha20 (readBytes)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedPath)
open Crypto.SHA512Blocks.ARM64.Caller (OrdinaryABI updateReturned)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)

def readInput (mem : Arm64.Memory) (ctx : Word) : Input :=
  let count := mem.read64 (ctx + 64#64)
  ⟨readState (readBytes mem ctx 64), count, readBytes mem (ctx + 72#64) (count.toNat % 128)⟩

def readPayload (entry : Arm64.State) : Array UInt8 :=
  (readBytes entry.mem (messageStart entry) (messageCount entry).toNat).toArray

private theorem readByte (m : Arm64.Memory) (p : Word) (len : Nat) (i : Fin len) :
    (readBytes m p len)[i.val].toBitVec = m.read8 (p + BitVec.ofNat 64 i.val) := by
  simp only [readBytes, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec]

theorem input_count (entry : Arm64.State) :
    (readInput entry.mem (entry.readReg64 .x0)).count = oldCount entry := rfl

theorem payload_size (entry : Arm64.State) : (readPayload entry).size = (messageCount entry).toNat := by
  simp [readPayload]

theorem short_reference_chain (input : Input) (message : Array UInt8)
    (short : (pending input message).size < 128) : chain input message = input.chain := by
  simp [chain, Nat.div_eq_of_lt short, readBlocks, compressBlocks]

theorem short_reference_tail (input : Input) (message : Array UInt8)
    (fit : input.count.toNat + message.size < 2^64)
    (short : (pending input message).size < 128) :
    (tail input message fit).toArray = pending input message := by
  apply Array.ext
  · rw [Vector.size_toArray, ← Crypto.Reference.SHA512Update.pending_remainder input message fit,
      Nat.mod_eq_of_lt short]
  · intro i lhs rhs
    have h : (pending input message).size / 128 = 0 := Nat.div_eq_of_lt short
    simp [tail, h]

structure StateMatches (m : Arm64.Memory) (ctx : Word) (reference : Input) : Prop where
  chain : (readInput m ctx).chain = reference.chain
  count : (readInput m ctx).count = reference.count
  tail : (readInput m ctx).tail.toArray = reference.tail.toArray

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem short_state_from_bytes {base : Word} {entry out : Arm64.State} (opening : Opening base entry)
    (short : (fill entry).toNat + (messageCount entry).toNat < 128)
    (fit : (readInput entry.mem (entry.readReg64 .x0)).count.toNat + (readPayload entry).size < 2^64)
    (count : (out.mem.read64 (entry.readReg64 .x0 + 64#64)).toNat =
      (oldCount entry).toNat + (messageCount entry).toNat)
    (copied : ∀ i : Fin (messageCount entry).toNat,
      out.mem.read8 (entry.readReg64 .x0 + 72#64 + fill entry + BitVec.ofNat 64 i.val) =
        entry.mem.read8 (messageStart entry + BitVec.ofNat 64 i.val))
    (outside : ∀ p, ¬ (saveArea entry).Contains p →
      8 ≤ (p - (entry.readReg64 .x0 + 64#64)).toNat →
      (messageCount entry).toNat ≤ (p - (entry.readReg64 .x0 + 72#64 + fill entry)).toNat →
      out.mem.cells p = entry.mem.cells p) :
    StateMatches out.mem (entry.readReg64 .x0)
      (update (readInput entry.mem (entry.readReg64 .x0)) (readPayload entry) fit).2 := by
  let ctx := entry.readReg64 .x0
  let input := readInput entry.mem ctx
  let message := readPayload entry
  let n := (messageCount entry).toNat
  let k := (fill entry).toNat
  let result := readInput out.mem ctx
  let ref := (update input message fit).2
  have nk : k + n < 128 := short
  have width : input.tail.toArray.size = k := by
    rw [Vector.size_toArray]
    change (oldCount entry).toNat % 128 = (fill entry).toNat
    exact (fill_size entry).symm
  have kEq : input.count.toNat % 128 = k := (Vector.size_toArray _).symm.trans width
  have msgSize : message.size = n := payload_size entry
  have size : (pending input message).size = k + n := by rw [pending, Array.size_append, width, msgSize]
  have sz : (pending input message).size < 128 := size ▸ nk
  have word : result.count = ref.count := by
    apply BitVec.eq_of_toNat_eq
    change (out.mem.read64 (ctx + 64#64)).toNat = (Crypto.Reference.SHA512Update.count input message).toNat
    rw [count, Crypto.Reference.SHA512Update.count_exact _ _ fit, input_count, payload_size]
  have liveSize : result.count.toNat % 128 = k + n := by
    rw [word]
    change (Crypto.Reference.SHA512Update.count input message).toNat % 128 = _
    rw [← Crypto.Reference.SHA512Update.pending_remainder input message fit, size, Nat.mod_eq_of_lt nk]
  let dst := regionSlice (initialContext entry) (72 + k) n
  let countArea := regionSlice (initialContext entry) 64 8
  have dstFits : 72 + k + n ≤ (initialContext entry).bytes := by change 72 + k + n ≤ 200; omega
  have countFits : 64 + 8 ≤ (initialContext entry).bytes := by change 72 ≤ 200; decide
  have dstValid := regionSlice_valid _ _ _ opening.ctxValid dstFits
  have countValid := regionSlice_valid _ _ _ opening.ctxValid countFits
  have address : ctx + 72#64 + fill entry = dst.base := by
    change _ = ctx + BitVec.ofNat 64 (72 + k)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, show BitVec.ofNat 64 k = fill entry from BitVec.ofNat_toNat 64 _]
  have frame (offset : Nat) (valid : offset < 200)
      (notDst : ¬ dst.Contains (ctx + BitVec.ofNat 64 offset))
      (notCount : ¬ countArea.Contains (ctx + BitVec.ofNat 64 offset)) :
      out.mem.read8 (ctx + BitVec.ofNat 64 offset) = entry.mem.read8 (ctx + BitVec.ofNat 64 offset) := by
    let p := ctx + BitVec.ofNat 64 offset
    have here : (initialContext entry).Contains p := caller_region_contains_offset _ opening.ctxValid _ valid
    apply read8_of_cell
    exact outside p (fun h => opening.separateContext p ⟨here, h⟩)
      (caller_outside_delta _ countValid _ notCount)
      (by rw [address]; exact caller_outside_delta _ dstValid _ notDst)
  have unchanged (off bytes : Nat) (bounds : off + bytes ≤ 64 ∨ off = 72 ∧ bytes = k)
      (i : Fin bytes) :
      out.mem.read8 (ctx + BitVec.ofNat 64 (off + i.val)) =
        entry.mem.read8 (ctx + BitVec.ofNat 64 (off + i.val)) := by
    have offFits : off + bytes ≤ (initialContext entry).bytes := by
      change off + bytes ≤ 200
      rcases bounds with h | ⟨rfl, rfl⟩ <;> omega
    let area := regionSlice (initialContext entry) off bytes
    let p := ctx + BitVec.ofNat 64 (off + i.val)
    have address : p = area.base + BitVec.ofNat 64 i.val := by
      change ctx + BitVec.ofNat 64 (off + i.val) = (ctx + BitVec.ofNat 64 off) + BitVec.ofNat 64 i.val
      rw [BitVec.ofNat_add, BitVec.add_assoc]
    have here : area.Contains p := by
      rw [address]
      exact caller_region_contains_offset _ (regionSlice_valid _ _ _ opening.ctxValid offFits) _ i.isLt
    have awayDst : area.Disjoint dst :=
      regionSlices_disjoint _ _ _ _ _ opening.ctxValid (by rcases bounds with h | ⟨rfl, rfl⟩ <;> omega) dstFits
    have awayCount : ¬ countArea.Contains p := by
      rcases bounds with h | ⟨rfl, rfl⟩
      · exact fun hit => regionSlices_disjoint _ _ _ _ _ opening.ctxValid h countFits _ ⟨here, hit⟩
      · exact fun hit => regionSlices_disjoint _ _ _ _ _ opening.ctxValid (by decide : 64 + 8 ≤ 72) offFits _
          ⟨hit, here⟩
    exact frame _ (by have := i.isLt; change off + bytes ≤ 200 at offFits; omega)
      (fun hit => awayDst _ ⟨here, hit⟩) awayCount
  refine ⟨?_, word, ?_⟩
  · change result.chain = chain input message
    rw [short_reference_chain input message sz]
    change readState (readBytes out.mem ctx 64) = readState (readBytes entry.mem ctx 64)
    apply congrArg readState
    apply Vector.ext
    intro i hi
    apply UInt8.toBitVec_inj.mp
    rw [readByte out.mem _ 64 ⟨i, hi⟩, readByte entry.mem _ 64 ⟨i, hi⟩]
    simpa only [Nat.zero_add] using unchanged 0 64 (.inl (by decide)) ⟨i, hi⟩
  · change result.tail.toArray = (tail input message fit).toArray
    rw [short_reference_tail input message fit sz]
    apply Array.ext
    · rw [Vector.size_toArray, liveSize, size]
    · intro i lhs rhs
      have bound : i < result.count.toNat % 128 := by simpa using lhs
      have seen : (result.tail[i]'bound).toBitVec = out.mem.read8 (ctx + 72#64 + BitVec.ofNat 64 i) :=
        readByte out.mem (ctx + 72#64) (result.count.toNat % 128) ⟨i, bound⟩
      apply UInt8.toBitVec_inj.mp
      change (result.tail[i]'bound).toBitVec = _
      rw [seen]
      by_cases old : i < k
      · have live : i < input.count.toNat % 128 := kEq ▸ old
        have first : (pending input message)[i]'rhs = input.tail[i]'live := by
          unfold pending
          rw [Array.getElem_append_left (by rw [width]; exact old)]
          rfl
        rw [first]
        have prior : (input.tail[i]'live).toBitVec = entry.mem.read8 (ctx + 72#64 + BitVec.ofNat 64 i) :=
          readByte entry.mem (ctx + 72#64) (input.count.toNat % 128) ⟨i, live⟩
        rw [prior]
        have preserved := unchanged 72 k (.inr ⟨rfl, rfl⟩) ⟨i, old⟩
        rw [BitVec.ofNat_add, ← BitVec.add_assoc] at preserved
        exact preserved
      · have jlt : i - k < n := by rw [liveSize] at bound; omega
        have split : i = k + (i - k) := by omega
        have second : (pending input message)[i]'rhs = message[i - k]'(by rw [msgSize]; exact jlt) := by
          unfold pending
          rw [Array.getElem_append_right (by rw [width]; omega)]
          congr 1
          rw [width]
        rw [second]
        have got := copied ⟨i - k, jlt⟩
        have pos : ctx + 72#64 + fill entry + BitVec.ofNat 64 (i - k) =
            ctx + 72#64 + BitVec.ofNat 64 i := by
          rw [BitVec.add_assoc, ← show BitVec.ofNat 64 k = fill entry from BitVec.ofNat_toNat 64 _,
            ← BitVec.ofNat_add, ← split]
        rw [pos] at got
        change _ = ((readBytes entry.mem (messageStart entry) n)[i - k]'jlt).toBitVec
        rw [readByte entry.mem _ n ⟨i - k, jlt⟩]
        exact got

def shortOutput (entry : Arm64.State) : Arm64.State :=
  let n := (messageCount entry).toNat
  if fill entry = 0#64 then updateReturned (tailOnly entry) n
  else finish (refillRouted (described entry) n)

theorem short_update_matches_ethereum {base : Word} {entry : Arm64.State}
    (opening : Opening base entry) (desc : DescriptorPlacement entry) (memory : UpdateMemory entry)
    (short : (fill entry).toNat + (messageCount entry).toNat < 128)
    (fit : (readInput entry.mem (entry.readReg64 .x0)).count.toNat + (readPayload entry).size < 2^64) :
    let ctx := entry.readReg64 .x0
    let input := readInput entry.mem ctx
    let output := shortOutput entry
    LinkedPath entry output ∧ OrdinaryABI entry output ∧
      StateMatches output.mem ctx (update input (readPayload entry) fit).2 ∧
      (readInput output.mem ctx).chain = ethLibChain input (readPayload entry) ∧
      (∀ p, ¬ (saveArea entry).Contains p →
        8 ≤ (p - (ctx + 64#64)).toNat →
        (messageCount entry).toNat ≤ (p - (ctx + 72#64 + fill entry)).toNat →
        output.mem.cells p = entry.mem.cells p) := by
  have noOverflow := fit
  rw [input_count, payload_size] at noOverflow
  have exactPath : LinkedPath entry (shortOutput entry) ∧ OrdinaryABI entry (shortOutput entry) ∧
      ((shortOutput entry).mem.read64 (entry.readReg64 .x0 + 64#64)).toNat =
        (oldCount entry).toNat + (messageCount entry).toNat ∧
      (∀ i : Fin (messageCount entry).toNat,
        (shortOutput entry).mem.read8 (entry.readReg64 .x0 + 72#64 + fill entry + BitVec.ofNat 64 i.val) =
          entry.mem.read8 (messageStart entry + BitVec.ofNat 64 i.val)) ∧
      (∀ p, ¬ (saveArea entry).Contains p →
        8 ≤ (p - (entry.readReg64 .x0 + 64#64)).toNat →
        (messageCount entry).toNat ≤ (p - (entry.readReg64 .x0 + 72#64 + fill entry)).toNat →
        (shortOutput entry).mem.cells p = entry.mem.cells p) := by
    unfold shortOutput
    split
    next empty =>
      have noBlocks : messageCount entry >>> 7 = 0#64 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        change (messageCount entry).toNat / 128 = 0
        exact Nat.div_eq_of_lt (by omega)
      simpa only [empty, BitVec.add_zero] using
        fresh_short_from_regions opening desc memory empty noBlocks noOverflow
    next active => exact partial_refill_from_regions opening desc memory active short noOverflow
  obtain ⟨path, abi, count, copied, frame⟩ := exactPath
  have states := short_state_from_bytes opening short fit count copied frame
  exact ⟨path, abi, states, states.chain.trans (seeded_chain_agrees _ _).symm, frame⟩

end Crypto.SHA512Update.ARM64
