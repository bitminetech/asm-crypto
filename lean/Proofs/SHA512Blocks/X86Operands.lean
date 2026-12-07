import Proofs.SHA512Blocks.X86CompressionTrace
import Proofs.SHA512Blocks.MemoryEncoding
import Proofs.SHA512OneShot.RISCV64MessageCodec
import Proofs.SHA512OneShot.MemoryOctets
import Proofs.SHA512OneShot.BlockSuffix
import Proofs.ARM64.ImportedCallerEntry

namespace Crypto.SHA512Blocks.X86_64

open X86
open Crypto.Baseline (Region)
open Crypto.Reference.SHA512Block (Block roundConstant)
open Crypto.Reference.SHA512Blocks (readBlocks readBlocks_length)
open Crypto.SHA512Block.X86_64 (hashAddress initialBlock initialWords frameCount digestWordAddress)
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta address_reconstruct read8_of_cell)
open Crypto.X86_64 (byteView byteView_read byteView_read64)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Poly1305.X86_64 (callerStack)
open Crypto.SHA512OneShot (drop_block_cons inputOctets)
open Crypto.SHA512OneShot.X86_64 (BlockOperand LoopInputs preparedBlock setup_effect runBlock runBlock_hash BlockResult)
open Crypto.SHA512OneShot.RISCV64 (blockWords)

def addresses (s : Cpu) : Addresses := ⟨hashAddress s, s.regs.get .rsi, s.regs.get .rdx⟩
def frame (s : Cpu) : Region := ⟨callerStack s 648#64, 696⟩
def scratch (s : Cpu) : Region := ⟨callerStack s 648#64, 648⟩
def spill (s : Cpu) : Region := ⟨(frame s).base + 640#64, 8⟩
def code (s : Cpu) : Region := ⟨s.rip, 1135⟩
def constants (s : Cpu) : Region := ⟨s.rip + 1136#64, 640⟩
def link (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩

def argumentBlocks (args : Arguments) : List Block := readBlocks args.data.toArray args.count.toNat

theorem length_args (args : Arguments) : (argumentBlocks args).length = args.count.toNat :=
  readBlocks_length _ _

structure EntryLayout (s : Cpu) (args : Arguments) : Prop where
  geometry : EntryMemory (addresses s) args.count (frame s) (code s) (constants s) (link s)
  canonicalImage : ∀ p, (code s).Contains p → canonical p = true
  aligned : (s.regs.get .rsp + 8#64).toNat % 16 = 0
  stackAvailable : 696 ≤ (s.regs.get .rsp).toNat
  live : s.ms = none
  canonicalReturn : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  initial : Encoded s.mem.read (addresses s) args
  roundConstants : ∀ i : Fin 80, s.mem.readSize .q ((constants s).base + wordOffset i.val) = roundConstant i

private theorem hits (r : Region) (valid : r.Valid) (p : Val)
    (relative : (p - r.base).toNat < r.bytes) : r.Contains p := by
  have found := caller_region_contains_offset r valid _ relative
  rw [address_reconstruct] at found
  exact found

theorem canonicalOff {s : Cpu} {args : Arguments} (entry : EntryLayout s args) (off : Nat) (fit : off < 1135) :
    canonical (s.rip + BitVec.ofNat 64 off) = true :=
  entry.canonicalImage _ (caller_region_contains_offset _ entry.geometry.codeValid off fit)

theorem entryCompression {s : Cpu} {args : Arguments} (entry : EntryLayout s args) :
    CompressorEntry s (argumentBlocks args) := by
  have value : s.mem.readSize .q (s.regs.get .rdx) = args.count := by
    rw [byteView_read64]
    apply count_read64
    intro i
    rw [byteView_read]
    exact entry.initial.2.2 i
  have protectedHash : ∀ p, (addresses s).hashRegion.Contains p → ¬ (frame s).Contains p :=
    fun p hash overlap => entry.geometry.hashStack p ⟨hash, overlap⟩
  refine ⟨entry.live, ?_, ?_, fun _ => canonicalOff entry 1115 (by decide), ?_, entry.canonicalReturn,
    ?_, ?_, ?_⟩
  · rw [value, length_args, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [length_args]
    exact args.count.isLt
  · intro j
    apply caller_outside_delta _ entry.geometry.frameValid
    intro within
    exact entry.geometry.immutable _ (.inr (.inl (caller_region_contains_offset _ entry.geometry.countValid _ j.isLt))) (.inr within)
  · intro j fit
    apply caller_outside_delta _ entry.geometry.frameValid
    exact protectedHash _ (caller_region_contains_offset _ entry.geometry.hashValid j fit)
  · intro i j
    apply caller_outside_delta _ entry.geometry.hashValid
    intro within
    apply protectedHash _ within
    rw [callerSavedBase, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
      ← show BitVec.ofNat 64 648 = 648#64 from rfl, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ entry.geometry.frameValid _
      ((show ∀ i : Fin 6, ∀ j : Fin 8, 648 + (Crypto.HMACSHA256.X86_64.savedOffset i + j.val) < 696
        by decide +kernel) i j)
  · intro j
    apply caller_outside_delta _ entry.geometry.hashValid
    intro within
    exact entry.geometry.immutable _
      (.inr (.inr (.inr (.inr (caller_region_contains_offset _ entry.geometry.linkValid _ j.isLt))))) (.inl within)

structure BlockSite (initial s : Cpu) (blockIndex : Nat) : Prop where
  pc : s.rip = initial.rip + 37#64
  stack : s.regs.get .rsp = (frame initial).base
  hash : hashAddress s = (addresses initial).hash
  source : s.regs.get .rsi = (addresses initial).data + BitVec.ofNat 64 (128 * blockIndex)
  live : s.ms = none
  immutable : ∀ p, ¬ (frame initial).Contains p → ¬ (addresses initial).hashRegion.Contains p →
    s.mem.read p = initial.mem.read p

private theorem scratchValid {s : Cpu} {args : Arguments} (entry : EntryLayout s args) : (scratch s).Valid := by
  have usable := entry.geometry.frameValid
  change (callerStack s 648#64).toNat + 696 ≤ 2^64 at usable
  change (callerStack s 648#64).toNat + 648 ≤ 2^64
  omega

private theorem scratchInside (s : Cpu) (p : Val) (hit : (scratch s).Contains p) : (frame s).Contains p := by
  change (callerStack s 648#64).toNat ≤ p.toNat ∧ p.toNat < (callerStack s 648#64).toNat + 648 at hit
  change (callerStack s 648#64).toNat ≤ p.toNat ∧ p.toNat < (callerStack s 648#64).toNat + 696
  omega

private theorem spillValid {s : Cpu} {args : Arguments} (entry : EntryLayout s args) : (spill s).Valid := by
  have full := entry.geometry.frameValid
  unfold Region.Valid at full
  have fit : (frame s).base.toNat + 640 < 2 ^ 64 := by change (frame s).base.toNat + 696 ≤ _ at full; omega
  unfold Region.Valid spill
  change ((frame s).base + 640#64).toNat + 8 ≤ _
  rw [BitVec.toNat_add, show (640#64).toNat = 640 from rfl, Nat.mod_eq_of_lt fit]
  change (frame s).base.toNat + 696 ≤ _ at full
  omega

private theorem spillInside {s : Cpu} {args : Arguments} (entry : EntryLayout s args) (p : Val)
    (hit : (spill s).Contains p) : (frame s).Contains p := by
  have full := entry.geometry.frameValid
  unfold Region.Valid at full
  have fit : (frame s).base.toNat + 640 < 2 ^ 64 := by change (frame s).base.toNat + 696 ≤ _ at full; omega
  unfold Region.Contains spill at hit
  change ((frame s).base + 640#64).toNat ≤ p.toNat ∧ p.toNat < ((frame s).base + 640#64).toNat + 8 at hit
  rw [BitVec.toNat_add, show (640#64).toNat = 640 from rfl, Nat.mod_eq_of_lt fit] at hit
  change (frame s).base.toNat ≤ p.toNat ∧ p.toNat < (frame s).base.toNat + 696
  omega

set_option maxRecDepth 8192 in
theorem firstOperand {initial s : Cpu} {args : Arguments} (entry : EntryLayout initial args)
    {i : Fin (argumentBlocks args).length} (site : BlockSite initial s i.val) :
    BlockOperand s ((argumentBlocks args).get i) := by
  let t := preparedBlock s
  have setup := setup_effect s site.live
  have pc : t.rip = initial.rip + 39#64 := by rw [show t = _ from setup, site.pc, BitVec.add_assoc]; rfl
  have sp : t.regs.get .rsp = (frame initial).base := by rw [show t = _ from setup, Regs.get_set_ne _ _ _ _ (by decide), site.stack]
  have hp : hashAddress t = (addresses initial).hash := by
    unfold hashAddress
    rw [show t = _ from setup, Regs.get_set_ne _ _ _ _ (by decide)]
    exact site.hash
  have src : t.regs.get .rsi = (addresses initial).data + BitVec.ofNat 64 (128 * i.val) := by
    rw [show t = _ from setup, Regs.get_set_ne _ _ _ _ (by decide), site.source]
  have table : t.rip + 1097#64 = (constants initial).base := by rw [pc, BitVec.add_assoc]; rfl
  have count : frameCount t = (spill initial).base := by rw [frameCount, sp]; rfl
  have mem : t.mem = s.mem := by rw [show t = _ from setup]
  have valid := entry.geometry
  have hi : i.val < args.count.toNat := by simpa only [length_args] using i.isLt
  have capacity : 128 * i.val + 128 ≤ 128 * args.count.toNat := by omega
  have apart (p : Val) (shared : (scope (addresses initial) args.count (frame initial) (code initial)
      (constants initial) (link initial)).shared p) : ¬ (frame initial).Contains p ∧ ¬ (addresses initial).hashRegion.Contains p :=
    ⟨fun h => valid.immutable p shared (.inr h), fun h => valid.immutable p shared (.inl h)⟩
  have dataAt (j : Nat) (fits : j < 128 * args.count.toNat) :
      (scope (addresses initial) args.count (frame initial) (code initial) (constants initial) (link initial)).shared
        ((addresses initial).data + BitVec.ofNat 64 j) :=
    .inl (caller_region_contains_offset _ valid.dataValid j fits)
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [setup]; exact site.live
  · rw [setup, Regs.get_set_same]; rfl
  · rw [pc]; exact canonicalOff entry 39 (by decide)
  · intro j k
    rw [src, sp, BitVec.add_assoc, BitVec.add_assoc, wordOffset, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    apply Nat.le_trans (by decide : 128 ≤ 696)
    exact caller_outside_delta _ valid.frameValid _ (apart _ (dataAt _ (by have := j.isLt; have := k.isLt; omega))).1
  · rw [pc, BitVec.add_assoc]; exact canonicalOff entry 59 (by decide)
  · rw [pc, BitVec.add_assoc]; exact canonicalOff entry 182 (by decide)
  · intro p relative
    rw [hp] at relative
    rw [sp]
    apply Nat.le_trans (by decide : 640 ≤ 696)
    exact caller_outside_delta _ valid.frameValid p (fun h => valid.hashStack p ⟨hits _ valid.hashValid p relative, h⟩)
  · intro p relative
    rw [table] at relative
    rw [sp]
    apply Nat.le_trans (by decide : 640 ≤ 696)
    exact caller_outside_delta _ valid.frameValid p (apart _ (.inr (.inr (.inr (.inl (hits _ valid.constantsValid p relative)))))).1
  · intro j
    rw [table, mem, ← entry.roundConstants j, byteView_read64, byteView_read64]
    apply read64_eq_of_cells
    intro k
    have offset : 8 * j.val + k.val < 640 := by have := j.isLt; have := k.isLt; omega
    rw [BitVec.add_assoc, wordOffset, ← BitVec.ofNat_add]
    have whereTable := apart _ (.inr (.inr (.inr (.inl (caller_region_contains_offset _ valid.constantsValid _ offset)))))
    exact congrArg (fun byte => some (none, byte)) (site.immutable _ whereTable.1 whereTable.2)
  · have block : (argumentBlocks args).get i =
        Crypto.Reference.SHA512Digest.blockAt args.data.toArray (128 * i.val) := by
      simp [argumentBlocks, readBlocks, List.get_eq_getElem]
    rw [block]
    apply Vector.ext
    intro j bound
    change (Vector.ofFn (fun k : Fin 16 => initialWords t k.val))[j] = _
    rw [Vector.getElem_ofFn, initialWords, src, mem, Crypto.SHA512Block.wellOrderedBytes, ← inputOctets]
    apply blockWords
    · simpa using capacity
    · intro k within
      let byte : Fin (128 * args.count.toNat) := ⟨128 * i.val + k, by omega⟩
      have outside := apart _ (dataAt byte.val byte.isLt)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, byteView_read, site.immutable _ outside.1 outside.2,
        entry.initial.2.1 byte, UInt8.ofBitVec_toBitVec]
      symm
      exact getElem!_pos args.data.toArray byte.val (by simpa using byte.isLt)
  · intro j
    rw [count, hp]
    apply caller_outside_delta _ valid.hashValid
    intro collide
    exact valid.hashStack _ ⟨collide, spillInside entry _ (caller_region_contains_offset _ (spillValid entry) j.val j.isLt)⟩
  · intro j k
    rw [digestWordAddress, count, hp, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply caller_outside_delta _ (spillValid entry)
    intro collide
    exact valid.hashStack _ ⟨caller_region_contains_offset _ valid.hashValid _ (by change 8 * j.val + k.val < 64; have := j.isLt; have := k.isLt; omega),
      spillInside entry _ collide⟩
  · rw [site.pc]; exact canonicalOff entry 37 (by decide)

theorem nextSite {initial s : Cpu} {args : Arguments} {i : Nat} {block : Block} {n : Nat}
    (entry : EntryLayout initial args) (site : BlockSite initial s i)
    (nz : BitVec.ofNat 64 n ≠ 0#64)
    (step : BlockResult s (runBlock s) block (BitVec.ofNat 64 n)) :
    BlockSite initial (runBlock s) (i + 1) := by
  refine ⟨?_, step.stack.trans site.stack, step.context.trans site.hash, ?_, step.live, ?_⟩
  · exact step.cursor.trans (by rw [if_neg nz, BitVec.add_zero, site.pc])
  · exact step.source.trans (by
      rw [site.source, BitVec.add_assoc, ← show BitVec.ofNat 64 128 = 128#64 from rfl, ← BitVec.ofNat_add]
      simp [Nat.mul_add])
  · intro p frameAway hashAway
    have scratchAway : 648 ≤ (p - s.regs.get .rsp).toNat := by
      rw [site.stack]
      exact caller_outside_delta _ (scratchValid entry) _ (fun hit => frameAway (scratchInside _ _ hit))
    have digestAway : 64 ≤ (p - hashAddress s).toNat := by
      rw [site.hash]
      exact caller_outside_delta _ entry.geometry.hashValid _ hashAway
    have same := read8_of_cell p (step.outside p scratchAway digestAway)
    rw [byteView_read, byteView_read] at same
    exact same.trans (site.immutable p frameAway hashAway)

private theorem nonzeroCount (n : Nat) (positive : 0 < n) (fits : n < 2^64) :
    BitVec.ofNat 64 n ≠ 0#64 := by
  intro h
  have value := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits] at value
  change n = 0 at value
  omega

set_option maxRecDepth 8192 in
theorem suffixInputs {initial : Cpu} {args : Arguments} (entry : EntryLayout initial args)
    (n k : Nat) (size : k + n = (argumentBlocks args).length)
    (s : Cpu) (site : BlockSite initial s k)
    (count : s.mem.readSize .q (frameCount s) = BitVec.ofNat 64 n) :
    LoopInputs ((argumentBlocks args).drop k) s := by
  induction n generalizing k s with
  | zero =>
    have atEnd : k = (argumentBlocks args).length := by omega
    rw [atEnd, List.drop_length]
    trivial
  | succ n ih =>
    let blocks := argumentBlocks args
    have index : k < blocks.length := by change k + (n + 1) = blocks.length at size; omega
    let i : Fin blocks.length := ⟨k, index⟩
    have ready := firstOperand (i := i) entry site
    have fits : blocks.length < 2 ^ 64 := by
      change (argumentBlocks args).length < _
      rw [length_args]
      exact args.count.isLt
    have sizeNext : k + 1 + n = blocks.length := by
      change k + (n + 1) = blocks.length at size
      omega
    have count' : s.mem.readSize .q (frameCount s) = BitVec.ofNat 64 n + 1#64 := by
      simpa only [Nat.succ_eq_add_one, BitVec.ofNat_add] using count
    have after := runBlock_hash s (blocks.get i) ready (BitVec.ofNat 64 n) site.live count'
    change LoopInputs (blocks.drop i.val) s
    rw [drop_block_cons blocks i]
    by_cases empty : n = 0
    · subst n
      have stop : k + 1 = blocks.length := by omega
      refine ⟨ready, ?_⟩
      rw [show i.val + 1 = blocks.length from stop, List.drop_length]
      trivial
    · exact ⟨ready, ih (k + 1) sizeNext _ (nextSite entry site (nonzeroCount n (by omega) (by omega)) after) after.count⟩

set_option maxRecDepth 8192 in
theorem firstSite {s : Cpu} {args : Arguments} (entry : EntryLayout s args)
    (nonempty : argumentBlocks args ≠ []) :
    BlockSite s (start (argumentBlocks args).length s) 0 := by
  have init := compressorStart s (argumentBlocks args) (entryCompression entry)
  refine ⟨init.cursor.trans (by rw [if_neg nonempty]), init.stack, init.context, ?_, init.live, ?_⟩
  · exact init.source.trans (BitVec.add_zero _).symm
  · intro p away _
    exact init.outside p (caller_outside_delta (frame s) entry.geometry.frameValid p away)

theorem inputFromEntry {s : Cpu} {args : Arguments} (entry : EntryLayout s args) :
    CompressorInput s (argumentBlocks args) := by
  have ready := entryCompression entry
  refine ⟨ready, ?_⟩
  by_cases nonempty : argumentBlocks args = []
  · rw [nonempty]
    trivial
  · have init := compressorStart s (argumentBlocks args) ready
    simpa only [List.drop_zero] using suffixInputs entry _ 0 (Nat.zero_add _) _
      (firstSite entry nonempty) (init.count nonempty)

end Crypto.SHA512Blocks.X86_64
