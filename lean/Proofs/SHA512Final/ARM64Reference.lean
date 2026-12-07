import Proofs.SHA512Final.ARM64Octets
import Proofs.SHA512Blocks.ARM64FinalReference

namespace Crypto.SHA512Final.ARM64

open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta runDecoded)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords writeWords_outside)
open Crypto.Reference.SHA512Block (Word Block State compress)
open Crypto.Reference.SHA512Digest (firstPadBlock lastPadBlock stateWords_injective)
open Crypto.Reference.SHA512Final (Input digestState finalize)
open Crypto.Reference.SHA512Blocks (readBlocks)
open Crypto.SHA512Block.ARM64 (hashAddress inputHash finalReturning emitDigest_effect serializedWord)
open Crypto.SHA512Blocks.ARM64 (argumentBlocks snapshot)
open Crypto.SHA512Blocks.ARM64.Caller
open Crypto.SHA512OneShot (blockFromBytes readBlock_fromOctets encodedLength_outside)
open Crypto.SHA512OneShot.ARM64 (clearIndex clearPrefix_effect length_effect)

def ChainLoaded (s : Arm64.State) (input : Input) : Prop :=
  ∀ i : Fin 8, s.mem.read64 (s.readReg64 .x0 + BitVec.ofNat 64 (8 * i.val)) = input.chain.words.get i

private theorem belowBuffer (p : Word) (off : Fin 64) :
    128 ≤ (p + BitVec.ofNat 64 off.val - (p + 72#64)).toNat := by
  have cancel (a b : Word) : a + b - (a + 72#64) = b - 72#64 := by bv_omega
  rw [cancel]
  exact (show ∀ i : Fin 64, 128 ≤ (BitVec.ofNat 64 i.val - 72#64).toNat by decide +kernel) off

private theorem selected_chain {base s input} (entry : BorrowEntry base s input) (tail : TailLoaded s input)
    (chain : ChainLoaded s input) (i : Fin 8) :
    (selected s input).mem.read64 (s.readReg64 .x0 + BitVec.ofNat 64 (8 * i.val)) = input.chain.words.get i := by
  refine Eq.trans ?_ (chain i)
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have fit : 8 * i.val + j.val < 64 := by have := i.isLt; have := j.isLt; omega
  exact (padding_replays entry.toOpeningEntry tail).other _
    (caller_region_contains_offset _ entry.stateValid _ (by change 8 * i.val + j.val < 200; omega))
    (belowBuffer _ ⟨_, fit⟩)

private theorem hashOfWords (s : Arm64.State) (prior : State)
    (same : ∀ i : Fin 8, s.mem.read64 (hashAddress s + BitVec.ofNat 64 (8 * i.val)) = prior.words.get i) :
    inputHash s = prior := by
  have hashWords (i : Fin 8) :
      (inputHash s).words.get i = s.mem.read64 (hashAddress s + BitVec.ofNat 64 (8 * i.val)) := by
    fin_cases i <;> rfl
  apply stateWords_injective
  apply Vector.ext
  intro i fit
  exact (hashWords ⟨i, fit⟩).trans (same ⟨i, fit⟩)

private theorem readArrayByte (m : Arm64.Memory) (p : Word) (n j : Nat) (h : j < n) :
    (Crypto.ChaCha20.readBytes m p n).toArray[j]! =
      UInt8.ofBitVec (m.read8 (p + BitVec.ofNat 64 j)) := by
  have size : (Crypto.ChaCha20.readBytes m p n).toArray.size = n := Vector.size_toArray _
  have fit : j < (Crypto.ChaCha20.readBytes m p n).toArray.size := (congrArg (j < ·) size).mpr h
  refine (getElem!_pos _ j fit).trans ?_
  rw [Vector.getElem_toArray]
  change (Vector.ofFn (fun i : Fin n => UInt8.ofBitVec (m.read8 (p + BitVec.ofNat 64 i.val))))[j] = _
  exact Vector.getElem_ofFn h

private theorem memoryBlock (m : Arm64.Memory) (p : Word) :
    blockFromBytes m p =
      Crypto.Reference.SHA512Digest.blockAt (Crypto.ChaCha20.readBytes m p 128).toArray 0 := by
  have size : 128 ≤ (Crypto.ChaCha20.readBytes m p 128).toArray.size := le_of_eq (Vector.size_toArray _).symm
  apply readBlock_fromOctets m p _ 0 size
  intro j h
  rw [Nat.zero_add]
  exact (readArrayByte m p 128 j h).symm

private theorem singletonSnapshot (s : Arm64.State) (b : Block)
    (bytes : blockFromBytes s.mem (s.readReg64 .x1) = b) :
    argumentBlocks (snapshot s 1#64) = [b] := by
  have one (m : Arm64.Memory) (p : Word) :
      readBlocks (Crypto.ChaCha20.readBytes m p 128).toArray 1 =
        [Crypto.Reference.SHA512Digest.blockAt (Crypto.ChaCha20.readBytes m p 128).toArray 0] := rfl
  change readBlocks (Crypto.ChaCha20.readBytes s.mem (s.readReg64 .x1) 128).toArray 1 = [b]
  exact (one s.mem (s.readReg64 .x1)).trans
    (congrArg (fun v => [v]) ((memoryBlock s.mem (s.readReg64 .x1)).symm.trans bytes))

set_option maxRecDepth 8192 in
private theorem after_extra_chain {base s input} (entry : BorrowEntry base s input) (tail : TailLoaded s input)
    (chain : ChainLoaded s input) (long : 112 ≤ input.count.toNat % 128) (i : Fin 8) :
    (afterExtra s input).mem.read64 (s.readReg64 .x0 + BitVec.ofNat 64 (8 * i.val)) =
      (compress (firstPadBlock (paddingWitness input)) input.chain).words.get i := by
  let chosen := selected s input
  let next := extraEntry chosen
  let back := afterExtra s input
  have prior := padding_replays entry.toOpeningEntry tail
  have pos := prior.pc.trans (congrArg ((base + 464#64) + ·) (if_neg (Nat.not_lt_of_ge long)))
  have handoff := extraEntry_effect chosen pos
  obtain ⟨site, admitted⟩ := extra_borrow entry tail long
  have address : hashAddress next = s.readReg64 .x0 := site.context
  have hash : inputHash next = input.chain := by
    apply hashOfWords
    intro j
    exact (congrArg (fun q : Word => next.mem.read64 (q + BitVec.ofNat 64 (8 * j.val))) address).trans
      ((congrArg (fun m : Arm64.Memory => m.read64 _) handoff.memory).trans (selected_chain entry tail chain j))
  have assigned := singletonSnapshot next _ (extra_octets entry tail long)
  have result := admitted.result.hash i
  rw [show argumentBlocks (snapshot next 1#64) = _ from assigned, hash] at result
  exact (congrArg (fun q : Word => back.mem.read64 (q + BitVec.ofNat 64 (8 * i.val))) address).symm.trans result

private def priorChain (input : Input) :=
  if input.count.toNat % 128 < 112 then input.chain else compress (firstPadBlock (paddingWitness input)) input.chain

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem length_chain {base s input} (entry : BorrowEntry base s input) (tail : TailLoaded s input)
    (chain : ChainLoaded s input) (i : Fin 8) :
    (beforeLength s input.count).mem.read64 (s.readReg64 .x0 + BitVec.ofNat 64 (8 * i.val)) =
      (priorChain input).words.get i := by
  let target := s.readReg64 .x0
  let atWord := target + BitVec.ofNat 64 (8 * i.val)
  by_cases short : input.count.toNat % 128 < 112
  · rw [show beforeLength s input.count = selected s input from if_pos short, priorChain, if_pos short]
    exact selected_chain entry tail chain i
  · have long := Nat.le_of_not_gt short
    let chosen := selected s input
    let next := extraEntry chosen
    let old := afterExtra s input
    let indexed := runDecoded clearIndex old
    have prior := padding_replays entry.toOpeningEntry tail
    obtain ⟨_, admitted⟩ := extra_borrow entry tail long
    have access := (before_length_replays entry tail).2 long
    have clear := clearPrefix_effect indexed (indexEffects old).2.1 (clearReady old access) 14 (by decide)
    have source : indexed.readReg64 .x21 = target + 72#64 :=
      (indexEffects old).2.2.trans ((admitted.result.registers.regs 21 (by decide)).trans
        ((show next.readReg64 .x21 = chosen.readReg64 .x21 from rfl).trans prior.buffer))
    have cleared : (clearExtraBuffer old).mem = writeWords old.mem (target + 72#64) (fun _ => 0#64) 14 :=
      clear.memory.trans (congrArg₂ (fun m q => writeWords m q (fun _ => 0#64) 14) (indexEffects old).1 source)
    have same : beforeLength s input.count = clearExtraBuffer old := if_neg short
    have keep : (clearExtraBuffer old).mem.read64 atWord = old.mem.read64 atWord := by
      apply read64_eq_of_cells
      intro j
      rw [cleared, show atWord = _ from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact writeWords_outside old.mem (target + 72#64) (fun _ => 0#64) 14 _ ((by decide : 112 ≤ 128).trans
        (belowBuffer target ⟨8 * i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩))
    have post : old.mem.read64 atWord = (priorChain input).words.get i := by
      rw [priorChain, if_neg short]
      exact after_extra_chain entry tail chain long i
    exact (congrArg (fun st : Arm64.State => st.mem.read64 atWord) same).trans (keep.trans post)

set_option maxRecDepth 8192 in
theorem last_chain {base s input} (entry : BorrowEntry base s input) (tail : TailLoaded s input)
    (chain : ChainLoaded s input) : inputHash (lastEntry s input) = priorChain input := by
  let t := beforeLength s input.count
  let next := lastEntry s input
  obtain ⟨site, _⟩ := last_block entry tail
  have address : hashAddress next = s.readReg64 .x0 := site.context
  have regs := length_state entry tail
  have memory : next.mem = _ := last_memory entry tail
  apply hashOfWords
  intro i
  rw [address]
  refine Eq.trans ?_ (length_chain entry tail chain i)
  apply read64_eq_of_cells
  intro j
  rw [memory, regs.buffer, BitVec.add_assoc, ← BitVec.ofNat_add]
  apply encodedLength_outside
  let p := s.readReg64 .x0
  change 16 ≤ (p + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val - (p + 184#64)).toNat
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.sub_sub, BitVec.add_comm p, BitVec.add_sub_cancel]
  exact (show ∀ k : Fin 64, 16 ≤ (BitVec.ofNat 64 k.val - 184#64).toNat by decide +kernel)
    ⟨8 * i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩

private theorem transportedDigest {m n : Arm64.Memory} (memory : m = n)
    {a b : Word} (address : a = b) (input : Input) (i : Fin 64)
    (value : n.read8 (b + BitVec.ofNat 64 i.val) =
      ((compress (lastPadBlock (paddingWitness input)) (priorChain input)).bytes.get i).toBitVec) :
    m.read8 (a + BitVec.ofNat 64 i.val) = ((finalize input).2.2.get i).toBitVec := by
  rw [memory, address]
  exact value.trans (congrArg (fun st : State => (st.bytes.get i).toBitVec) (digestState_witness input).symm)

private theorem returnMem (s : Arm64.State) : (finalReturning s).mem = s.mem := rfl

set_option maxRecDepth 8192 in
theorem final_memory {base s input} (entry : OutputEntry base s input) (tail : TailLoaded s input) :
    (finalDone s input.count).mem = (finalOutput s input.count).mem := by
  have restored := (final_native entry tail).2.memory
  exact restored.trans (returnMem (finalOutput s input.count))

set_option maxRecDepth 8192 in
theorem padded_output {base s input} (entry : BorrowEntry base s input) (tail : TailLoaded s input) :
    (paddedFinal s input.count).readReg64 .x20 = s.readReg64 .x1 := by
  have ready := length_state entry tail
  have effect := length_effect (beforeLength s input.count) input.count (length_grants entry tail)
  exact effect.output.trans ready.digest

set_option maxRecDepth 8192 in
theorem emitted_digest {base s input} (entry : OutputEntry base s input) (tail : TailLoaded s input)
    (chain : ChainLoaded s input) (i : Fin 64) :
    (finalOutput s input.count).mem.read8 ((paddedFinal s input.count).readReg64 .x20 + BitVec.ofNat 64 i.val) =
      ((compress (lastPadBlock (paddingWitness input)) (priorChain input)).bytes.get i).toBitVec := by
  let padded := paddedFinal s input.count
  let next := lastEntry s input
  have borrow := entry.toBorrowEntry
  have preparation := preparation_grants borrow tail
  obtain ⟨_, pc, _, _⟩ := finalPreparation_replays s preparation entry.pc entry.text entry.live
  obtain ⟨_, admitted⟩ := last_block borrow tail
  have loop := digest_site entry tail
  have assigned := singletonSnapshot next _ (last_octets borrow tail)
  exact lastDigest_reference padded _ _ pc admitted assigned (last_chain borrow tail chain) loop.grant i

set_option maxRecDepth 8192 in
theorem final_digest {base s input} (entry : OutputEntry base s input) (tail : TailLoaded s input)
    (chain : ChainLoaded s input) (i : Fin 64) :
    (finalDone s input.count).mem.read8 (s.readReg64 .x1 + BitVec.ofNat 64 i.val) =
      ((finalize input).2.2.get i).toBitVec :=
  transportedDigest (final_memory entry tail) (padded_output entry.toBorrowEntry tail).symm input i
    (emitted_digest entry tail chain i)

private theorem digestReset_memory (s : Arm64.State) : (runDecoded digestReset s).mem = s.mem := rfl

private theorem preserve_chain_write (s : Arm64.State) (output : Word) (i : Fin 8)
    (away : ∀ j : Fin 8, 64 ≤ (s.readReg64 .x19 + BitVec.ofNat 64 (8 * i.val) +
      BitVec.ofNat 64 j.val - output).toNat) :
    (writeWords s.mem output (serializedWord s) 8).read64 (s.readReg64 .x19 + BitVec.ofNat 64 (8 * i.val)) =
      s.mem.read64 (s.readReg64 .x19 + BitVec.ofNat 64 (8 * i.val)) := by
  apply read64_eq_of_cells
  intro j
  exact writeWords_outside _ _ _ _ _ (away j)

private theorem transportWord {m n : Arm64.Memory} (mem : m = n) {p q : Word} (pointer : p = q)
    (value : Word) (word : n.read64 q = value) : m.read64 p = value := by
  rw [mem, pointer, word]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem final_chain {base s input} (entry : OutputEntry base s input) (tail : TailLoaded s input)
    (chain : ChainLoaded s input) (i : Fin 8) :
    (finalDone s input.count).mem.read64 (s.readReg64 .x0 + BitVec.ofNat 64 (8 * i.val)) =
      (digestState input).words.get i := by
  let core := lastEntry s input
  let padded := paddedFinal s input.count
  let endBlock := shortReturned padded
  let digest := digestSite s input
  let out := finalOutput s input.count
  let offset := BitVec.ofNat 64 (8 * i.val)
  let target := s.readReg64 .x0 + offset
  let digestWord := digest.readReg64 .x19 + offset
  let hashWord := hashAddress core + offset
  obtain ⟨site, admitted⟩ := last_block entry.toBorrowEntry tail
  have loop := digest_site entry tail
  have assigned := singletonSnapshot core _ (last_octets entry.toBorrowEntry tail)
  have state := last_chain entry.toBorrowEntry tail chain
  have result := admitted.result.hash i
  rw [show argumentBlocks (snapshot core 1#64) = _ from assigned, state] at result
  have expected := congrArg (fun st : State => st.words.get i) (digestState_witness input).symm
  have value : endBlock.mem.read64 hashWord = (digestState input).words.get i := result.trans expected
  have mapped : digest.mem = endBlock.mem := digestReset_memory endBlock
  have destination : digest.readReg64 .x19 = hashAddress core := loop.state.trans site.context.symm
  have atDigest : digest.mem.read64 digestWord = (digestState input).words.get i :=
    transportWord mapped (congrArg (· + offset) destination) _ value
  have away (j : Fin 8) : 64 ≤ (digestWord + BitVec.ofNat 64 j.val - digest.readReg64 .x20).toNat := by
    let p := digestWord + BitVec.ofNat 64 j.val
    have stateCell : (stateRegion s).Contains p := by
      change (stateRegion s).Contains (digest.readReg64 .x19 + offset + BitVec.ofNat 64 j.val)
      rw [loop.state, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ entry.stateValid _
        (by change 8 * i.val + j.val < 200; have := i.isLt; have := j.isLt; omega)
    rw [loop.output]
    exact caller_outside_delta (digestRegion s) entry.digestValid p
      (fun outCell => entry.digestState p ⟨outCell, stateCell⟩)
  have emit := emitDigest_effect digest loop.grant 8 (by decide)
  have stored : out.mem.read64 digestWord = digest.mem.read64 digestWord :=
    (congrArg (fun m : Arm64.Memory => m.read64 digestWord) emit.memory).trans
      (preserve_chain_write digest (digest.readReg64 .x20) i away)
  exact transportWord (final_memory entry tail) (congrArg (· + offset) loop.state.symm) _
    (stored.trans atDigest)

end Crypto.SHA512Final.ARM64
