import Proofs.SHA512Final.X86Octets
import Proofs.SHA512Blocks.X86FinalReference

namespace Crypto.SHA512Final.X86_64

open X86 Crypto.Baseline
open Crypto.Reference.SHA512Block (State compress)
open Crypto.Reference.SHA512Digest (firstPadBlock lastPadBlock)
open Crypto.Reference.SHA512Final (Input digestState)
open Crypto.ARM64.Imported (caller_outside_delta read8_of_cell caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.X86_64 (byteView byteView_read)
open Crypto.SHA512Block.X86_64
open Crypto.SHA512Blocks.X86_64 (argumentBlocks snapshot returned)
open Crypto.SHA512Blocks.X86_64.Caller (digestCore savedRead clearKeepsByte lengthWords resetIndex)
open Crypto.SHA512OneShot (encodedLengthMemory encodedLength_outside)
open Crypto.SHA512OneShot.X86_64 (finalLength_memory clearIndex clearPrefix_effect lengthRead_effect length_keepsReg)

def ChainLoaded (s : Cpu) (input : Input) : Prop :=
  ∀ i : Fin 8, s.mem.readSize .q (s.regs.get .rdi + BitVec.ofNat 64 (8 * i.val)) = input.chain.words.get i

abbrev address (s : Cpu) (i : Fin 8) := s.regs.get .rdi + BitVec.ofNat 64 (8 * i.val)

theorem chainMemoryGaps (s : Cpu) (i j : Fin 8) :
    let p := address s i + BitVec.ofNat 64 j.val
    128 ≤ (p - (s.regs.get .rdi + 72#64)).toNat ∧
    16 ≤ (p - (s.regs.get .rdi + 72#64 + 112#64)).toNat := by
  have cancel (a b c : Val) : a + b - (a + c) = b - c := by bv_omega
  simp only [address, BitVec.add_assoc, cancel]
  revert i j
  decide +kernel

theorem chain_byte_context {base a s input} (entry : Entry base a s input) (i j : Fin 8) :
    (context s).Contains (address s i + BitVec.ofNat 64 j.val) := by
  rw [show address s i = s.regs.get .rdi + BitVec.ofNat 64 (8 * i.val) from rfl,
    BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ entry.contextValid _ (by change 8 * i.val + j.val < 200; omega)

theorem stackGaps {base a s input} (entry : BorrowEntry base a s input) (p : Val)
    (ctx : (context s).Contains p) :
    8 ≤ (p - (s.regs.get .rsp - 56#64)).toNat ∧ 8 ≤ (p - (s.regs.get .rsp - 64#64)).toNat := by
  have gap (start : Nat) (fits : start + 8 ≤ 760) : 8 ≤
      (p - ((stack s).base + BitVec.ofNat 64 start)).toNat := by
    let slot := regionSlice (stack s) start 8
    exact caller_outside_delta slot (regionSlice_valid _ _ _ entry.stackValid fits) p
      (fun inside => entry.stateStack p ⟨ctx, regionSlice_inside _ _ _ entry.stackValid fits p inside⟩)
  have count (r : Val) : r - 56#64 = r - 760#64 + 704#64 := by bv_omega
  have link (r : Val) : r - 64#64 = r - 760#64 + 696#64 := by bv_omega
  rw [count, link]
  exact ⟨gap 704 (by decide), gap 696 (by decide)⟩

set_option maxRecDepth 8192 in
theorem selected_chain {base a s input} (entry : Entry base a s input) (chain : ChainLoaded s input)
    (i : Fin 8) : (selected s input).mem.readSize .q (address s i) = input.chain.words.get i := by
  refine Eq.trans ?_ (chain i)
  apply Mem.readN_congr _ _ _ 8
  intro j fit
  let p := address s i + BitVec.ofNat 64 j
  let k : Fin 8 := ⟨j, fit⟩
  have ctx := chain_byte_context entry i k
  exact ((selection entry).outside p (chainMemoryGaps s i k).1).trans
    (savedRead s entry.live p (caller_outside_delta (saved s) entry.savedValid p
      (fun inside => entry.savedContext p ⟨ctx, inside⟩)))

theorem hash_of_words (core : Cpu) (ptr : Val) (expected : State)
    (address : hashAddress core = ptr)
    (word : ∀ i : Fin 8, core.mem.readSize .q (ptr + BitVec.ofNat 64 (8 * i.val)) = expected.words.get i) :
    inputHash core = expected := by
  have eq (i : Fin 8) : (inputHash core).words.get i = expected.words.get i := by
    have native : (inputHash core).words.get i =
        core.mem.readSize .q (hashAddress core + BitVec.ofNat 64 (8 * i.val)) := by
      fin_cases i <;> rfl
    exact native.trans ((congrArg (fun q : Val => core.mem.readSize .q (q + BitVec.ofNat 64 (8 * i.val)))
      address).trans (word i))
  apply (State.mk.injEq ..).mpr
  exact ⟨eq 0, eq 1, eq 2, eq 3, eq 4, eq 5, eq 6, eq 7⟩

set_option maxRecDepth 8192 in
theorem extra_hash {base a s input} (entry : BorrowEntry base a s input) (chain : ChainLoaded s input)
    (long : 112 ≤ input.count.toNat % 128) :
    inputHash (digestCore true (selected s input)) = input.chain := by
  let core := digestCore true (selected s input)
  have extra := extra_block entry long
  have choose := selection entry.toEntry
  apply hash_of_words core (s.regs.get .rdi) _ extra.placed.geometry.state
  intro i
  refine Eq.trans ?_ (selected_chain entry.toEntry chain i)
  apply Mem.readN_congr _ _ _ 8
  intro j fit
  let p := address s i + BitVec.ofNat 64 j
  have gaps := stackGaps entry p (chain_byte_context entry.toEntry i ⟨j, fit⟩)
  exact digest_keeps_other extra.placed choose.live choose.stack p gaps.1 gaps.2

abbrev extraChain (input : Input) := compress (firstPadBlock (paddingWitness input)) input.chain
abbrev extraCore (s : Cpu) (input : Input) := digestCore true (selected s input)
abbrev extraBack (s : Cpu) (input : Input) := returned 1 (extraCore s input)

theorem compress_one (blocks : List Crypto.Reference.SHA512Block.Block) (hash : State)
    (block : Crypto.Reference.SHA512Block.Block) (chain : State)
    (data : blocks = [block]) (state : hash = chain) :
    blocks.foldl (fun h b => compress b h) hash = compress block chain := by
  subst blocks
  subst hash
  rfl

theorem chain_from_block {core : Cpu} (sub : Crypto.SHA512Blocks.X86_64.Subcall core 1#64)
    (p : Val) (ptr : hashAddress core = p)
    (block : Crypto.Reference.SHA512Block.Block) (chain : State)
    (data : argumentBlocks (snapshot core 1#64) = [block]) (hash : inputHash core = chain)
    (i : Fin 8) :
    (returned 1 core).mem.readSize .q (p + BitVec.ofNat 64 (8 * i.val)) = (compress block chain).words.get i := by
  have computed := compress_one (argumentBlocks (snapshot core 1#64)) (inputHash core) block chain data hash
  exact (congrArg (fun q : Val => (returned 1 core).mem.readSize .q (q + BitVec.ofNat 64 (8 * i.val))) ptr).symm.trans
    ((sub.result.digest i).trans (congrArg (fun h : State => h.words.get i) computed))

set_option maxRecDepth 8192 in
theorem extra_chain {base a s input} (entry : BorrowEntry base a s input) (chain : ChainLoaded s input)
    (tail : TailLoaded s input) (long : 112 ≤ input.count.toNat % 128) (i : Fin 8) :
    (extraBack s input).mem.readSize .q (address s i) = (extraChain input).words.get i :=
  @chain_from_block (extraCore s input) (extra_block entry long).borrow (s.regs.get .rdi)
    (extra_block entry long).placed.geometry.state (firstPadBlock (paddingWitness input)) input.chain
    (snapshot_one (extraCore s input) (firstPadBlock (paddingWitness input)) (extra_octets entry tail long))
    (extra_hash entry chain long) i

end Crypto.SHA512Final.X86_64
