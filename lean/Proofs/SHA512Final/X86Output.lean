import Proofs.SHA512Final.X86Reference

namespace Crypto.SHA512Final.X86_64

open X86 Crypto.Baseline
open Crypto.Reference.SHA512Block (State compress)
open Crypto.Reference.SHA512Digest (firstPadBlock lastPadBlock)
open Crypto.Reference.SHA512Final (Input digestState)
open Crypto.ARM64.Imported (caller_outside_delta read8_of_cell caller_region_contains_offset)
open Crypto.X86_64 (byteView byteView_read)
open Crypto.SHA512Block.X86_64
open Crypto.SHA512Blocks.X86_64 (argumentBlocks snapshot returned)
open Crypto.SHA512Blocks.X86_64.Caller (digestCore clearKeepsByte lengthWords resetIndex)
open Crypto.SHA512OneShot (encodedLengthMemory encodedLength_outside)
open Crypto.SHA512OneShot.X86_64 (finalLength_memory clearIndex clearPrefix_effect lengthRead_effect length_keepsReg)

private def preceding (input : Input) : State :=
  if input.count.toNat % 128 < 112 then input.chain else extraChain input

private theorem clear_frame_word {base a s input back} (entry : BorrowEntry base a s input)
    (returned : ExtraReturn base s back) (p : Val)
    (gap : ∀ j < 8, 128 ≤ (p + BitVec.ofNat 64 j - (s.regs.get .rdi + 72#64)).toNat) :
    (Crypto.SHA512OneShot.X86_64.clearPrefix (run [clearIndex] back) 14).mem.readSize .q p =
      back.mem.readSize .q p := by
  apply Mem.readN_congr _ _ _ 8
  intro j fit
  exact clear_frame_byte entry returned (p + BitVec.ofNat 64 j) (gap j fit)

set_option maxRecDepth 8192 in
theorem clearing_keeps_chain {base a s input} (entry : BorrowEntry base a s input)
    (long : 112 ≤ input.count.toNat % 128) (i : Fin 8) :
    (clearAfterExtra s input).mem.readSize .q (address s i) =
      (extraBack s input).mem.readSize .q (address s i) :=
  @clear_frame_word base a s input (extraBack s input) entry (extra_return entry long) (address s i)
    (fun j fit => (chainMemoryGaps s i ⟨j, fit⟩).1)

set_option maxRecDepth 8192 in
private theorem ready_chain {base a s input} (entry : BorrowEntry base a s input) (chain : ChainLoaded s input)
    (tail : TailLoaded s input) (i : Fin 8) :
    (lengthReady s input).mem.readSize .q (address s i) = (preceding input).words.get i := by
  by_cases short : input.count.toNat % 128 < 112
  · have ready : lengthReady s input = selected s input := if_pos short
    have expected : preceding input = input.chain := if_pos short
    exact (congrArg (fun c : Cpu => c.mem.readSize .q (address s i)) ready).trans
      ((selected_chain entry.toEntry chain i).trans (congrArg (fun h : State => h.words.get i) expected).symm)
  · have long := Nat.le_of_not_gt short
    have ready : lengthReady s input = clearAfterExtra s input := if_neg short
    have expected : preceding input = extraChain input := if_neg short
    exact (congrArg (fun c : Cpu => c.mem.readSize .q (address s i)) ready).trans
      ((clearing_keeps_chain entry long i).trans ((extra_chain entry chain tail long i).trans
        (congrArg (fun h : State => h.words.get i) expected).symm))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3400000 in
private theorem last_hash {base a s input} (entry : BorrowEntry base a s input) (chain : ChainLoaded s input)
    (tail : TailLoaded s input) : inputHash (lastEntry s input) = preceding input := by
  let ready := lengthReady s input
  let written := lengthWords ready
  let core := lastEntry s input
  let ptr := s.regs.get .rdi + 72#64
  have before := length_ready entry
  have placed := last_dispatch entry
  have count : ready.mem.readSize .q (ready.regs.get .rbx + 64#64) = input.count :=
    (congrArg (fun p : Val => ready.mem.readSize .q (p + 64#64)) before.state).trans before.count
  have writtenMemory : byteView written.mem = encodedLengthMemory (byteView ready.mem) (ptr + 112#64) input.count :=
    (finalLength_memory ready _ before.live count).trans
      (congrArg (fun q => encodedLengthMemory (byteView ready.mem) (q + 112#64) input.count) before.buffer)
  have len := lengthRead_effect ready before.live input.count count
  have live : written.ms = none := (finalLengthStore_effect (finalLengthReady ready) len.live).live
  have stack := (length_keepsReg ready before.live input.count count .rsp (by decide) (by decide)).trans before.stack
  apply hash_of_words core _ _ placed.placed.geometry.state
  intro i
  refine Eq.trans ?_ (ready_chain entry chain tail i)
  apply Mem.readN_congr _ _ _ 8
  intro j fit
  let k : Fin 8 := ⟨j, fit⟩
  let p := address s i + BitVec.ofNat 64 j
  have gaps := stackGaps entry p (chain_byte_context entry.toEntry i k)
  have untouched := digest_keeps_other placed.placed live stack p gaps.1 gaps.2
  have width : (byteView written.mem).read8 p = (byteView ready.mem).read8 p :=
    (congrArg (fun mem : Arm64.Memory => mem.read8 p) writtenMemory).trans
      (read8_of_cell _ (encodedLength_outside _ _ _ _ (chainMemoryGaps s i k).2))
  exact untouched.trans ((byteView_read written.mem p).symm.trans (width.trans (byteView_read ready.mem p)))

private theorem digest_from_block {core : Cpu} (sub : Crypto.SHA512Blocks.X86_64.Subcall core 1#64)
    (ptr : Val) (located : hashAddress core = ptr)
    (block : Crypto.Reference.SHA512Block.Block) (chain wanted : State)
    (data : argumentBlocks (snapshot core 1#64) = [block]) (hash : inputHash core = chain)
    (reference : wanted = compress block chain) (i : Fin 8) :
    (returned 1 core).mem.readSize .q (ptr + BitVec.ofNat 64 (8 * i.val)) = wanted.words.get i :=
  (chain_from_block sub ptr located block chain data hash i).trans
    (congrArg (fun h : State => h.words.get i) reference).symm

set_option maxRecDepth 8192 in
theorem digest_chain {base a s input} (entry : BorrowEntry base a s input) (chain : ChainLoaded s input)
    (tail : TailLoaded s input) (i : Fin 8) :
    (digestSite s input).mem.readSize .q (address s i) = (digestState input).words.get i :=
  @digest_from_block (lastEntry s input) (last_dispatch entry).borrow (s.regs.get .rdi)
    (last_dispatch entry).placed.geometry.state (lastPadBlock (paddingWitness input)) (preceding input) (digestState input)
    (snapshot_one (lastEntry s input) (lastPadBlock (paddingWitness input)) (last_octets entry tail))
    (last_hash entry chain tail) (digestState_witness input) i

end Crypto.SHA512Final.X86_64
