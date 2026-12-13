import Proofs.ChaCha20.X86XorIteration
import Proofs.HMACSHA256.EncodedByteList

namespace Crypto.ChaCha20.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (address_reconstruct read8_of_cell)

def guardState (s : Cpu) : Cpu := s.setRip (s.rip + 5#64)
def literals (s : Cpu) : Val := constantAddress (guardState s)

def outsideScratch (s : Cpu) (p : Val) : Prop :=
  68 ≤ (p - s.regs.get .rsp).toNat ∧ 8 ≤ (p - callStack s).toNat

def separateOutput (s : Cpu) (p : Val) (n : Nat) : Prop :=
  ∀ i < n, ∀ j < streamLength s, atByte p i ≠ atByte (targetBase s) j

def immutable (s : Cpu) (p : Val) (n : Nat) : Prop :=
  (∀ i < n, outsideScratch s (atByte p i)) ∧ separateOutput s p n

structure StreamCode (pc : Val) : Prop where
  block : canonical (pc - 427#64) = true
  round : canonical (pc - 374#64) = true
  link : canonical (pc + 29#64) = true
  tail : canonical (pc + 77#64) = true
  words : canonical (pc + 40#64) = true
  bytes : canonical (pc + 79#64) = true
  exit : canonical (pc + 100#64) = true
  loop : canonical pc = true

structure StreamEntry (s : Cpu) : Prop where
  code : StreamCode s.rip
  live : s.stopped = false
  constant : s.readMem128 (literals s) = constantVector
  key : immutable s (streamKey s) 32
  nonce : immutable s (streamNonce s) 12
  literals : immutable s (literals s) 16
  source : immutable s (sourceBase s) (streamLength s)
  target : ∀ i < streamLength s, outsideScratch s (atByte (targetBase s) i)

private theorem outside_counter {s : Cpu} {p : Val} (outside : outsideScratch s p) :
    4 ≤ (p - counterStack s).toNat := by
  have bound := outside.1
  change 68 ≤ (p - s.regs.get .rsp).toNat at bound
  rw [counterStack, Crypto.HMACSHA256.copy_offset_distance p (s.regs.get .rsp) 64 (by omega)]
  omega

private theorem iteration_entry {s : Cpu} (entry : StreamEntry s) (positive : 0 < streamLength s) :
    IterationEntry (guardState s) := by
  have blockPC : callTarget (guardState s) = s.rip - 427#64 := by
    simp [guardState, callTarget, Cpu.setRip, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have roundPC : callTarget (guardState s) + 53#64 = s.rip - 374#64 := by
    rw [blockPC]
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have extent : chunkLength (guardState s) ≤ streamLength s := Nat.min_le_right _ _
  refine ⟨⟨entry.live, by rw [blockPC]; exact entry.code.block, by rw [roundPC]; exact entry.code.round,
      ?_, entry.constant, fun i hi => (entry.key.1 i hi).2, fun i hi => (entry.nonce.1 i hi).2,
      fun i hi => (entry.literals.1 i hi).2,
      fun i hi => outside_counter (entry.key.1 i hi),
      fun i hi => outside_counter (entry.nonce.1 i hi),
      fun i hi => outside_counter (entry.literals.1 i hi)⟩, ?_, ?_, ?_, ?_, ?_,
      fun i hi => entry.source.1 i (hi.trans_le extent), positive⟩
  · simpa only [callReturn, guardState, Cpu.setRip, BitVec.add_assoc] using entry.code.link
  · simpa only [guardState, Cpu.setRip, BitVec.add_assoc] using entry.code.tail
  · simpa only [guardState, Cpu.setRip, BitVec.add_assoc] using entry.code.words
  · simpa only [guardState, Cpu.setRip, BitVec.add_assoc] using entry.code.bytes
  · intro i hi j hj
    exact entry.source.2 i (hi.trans_le extent) j (hj.trans_le extent)
  · intro i hi j hj eq
    have hs := (entry.target j (hj.trans_le extent)).1
    rw [← show atByte (s.regs.get .rsp) i = atByte (targetBase s) j from eq,
      atByte_delta _ _ (by have : chunkLength (guardState s) ≤ 64 := Nat.min_le_left _ _; omega)] at hs
    have within := hi.trans_le (Nat.min_le_left _ _); omega

def runChunks : Nat → Cpu → Cpu
  | 0, s => execute inputGuard s
  | n + 1, s =>
    let after := runSlice (execute inputGuard s)
    if streamLength s < 64 then after else runChunks n (execute advanceStream after)

attribute [local irreducible] execute runSlice

private theorem guarded (s : Cpu) (entry : StreamEntry s) (positive : 0 < streamLength s) :
    let t := execute inputGuard s
    t.rip = (guardState s).rip ∧ t.mem = s.mem ∧ t.regs = s.regs ∧ t.stopped = false := by
  have h := guard_effect s entry.live entry.code.exit
  simpa only [if_neg (Nat.ne_of_gt positive)] using h

private theorem guard_state_eq (s : Cpu) (entry : StreamEntry s) (positive : 0 < streamLength s) :
    let t := execute inputGuard s
    t.rip = s.rip + 5#64 ∧ t.mem = s.mem ∧ t.regs = s.regs ∧ t.stopped = false :=
  guarded s entry positive

theorem iteration_from_guard {s : Cpu} (entry : StreamEntry s) (positive : 0 < streamLength s) :
    IterationEntry (execute inputGuard s) := by
  let g := execute inputGuard s
  have ⟨pc, mem, regs, live⟩ := guarded s entry positive
  have canonical := iteration_entry entry positive
  have shape : ∀ r, g.regs.get r = (guardState s).regs.get r := fun r => congrArg (·.get r) regs
  have k : streamKey g = streamKey (guardState s) := shape _
  have n : streamNonce g = streamNonce (guardState s) := shape _
  have sp : g.regs.get .rsp = (guardState s).regs.get .rsp := shape _
  have src : sourceBase g = sourceBase (guardState s) := shape _
  have dst : targetBase g = targetBase (guardState s) := shape _
  have count : streamLength g = streamLength (guardState s) := congrArg BitVec.toNat (shape _)
  have size : chunkLength g = chunkLength (guardState s) := congrArg (min 64) count
  have call : callTarget g = callTarget (guardState s) := congrArg (· - 432#64) pc
  have ret : callReturn g = callReturn (guardState s) := congrArg (· + 24#64) pc
  have read : constantAddress g = constantAddress (guardState s) := congrArg (· + 0x480#64) call
  have stack : callStack g = callStack (guardState s) := congrArg (· - 8#64) sp
  have ctr : counterStack g = counterStack (guardState s) := congrArg (· + 64#64) sp
  change IterationEntry g
  refine ⟨⟨live, by rw [call]; exact canonical.block.target, by rw [call]; exact canonical.block.round,
    by rw [ret]; exact canonical.block.link, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    by rw [pc]; exact canonical.tail, by rw [pc]; exact canonical.wordLoop,
    by rw [pc]; exact canonical.byteLoop, ?_, ?_, ?_, by rw [count]; exact positive⟩
  · rw [read, readMem128_reference, mem, ← readMem128_reference]
    exact entry.constant
  · simpa only [k, stack] using canonical.block.keyStack
  · simpa only [n, stack] using canonical.block.nonceStack
  · simpa only [read, stack] using canonical.block.constantStack
  · simpa only [k, ctr] using canonical.block.keyCounter
  · simpa only [n, ctr] using canonical.block.nonceCounter
  · simpa only [read, ctr] using canonical.block.constantCounter
  · simpa only [src, dst, size] using canonical.inputSeparate
  · simpa only [sp, dst, size] using canonical.scratchSeparate
  · simpa only [src, sp, stack, size] using canonical.inputStable

def copiedChunk (s : Cpu) : Cpu := runSlice (execute inputGuard s)
def advancedChunk (s : Cpu) : Cpu := execute advanceStream (copiedChunk s)

structure ChunkResult (s out : Cpu) : Prop where
  bytes : ∀ i, ∀ within : i < chunkLength s,
    (byteView out.mem).read8 (atByte (targetBase s) i) =
      (byteView s.mem).read8 (atByte (sourceBase s) i) ^^^
        ((Crypto.Reference.chacha20Block (readBytes (byteView s.mem) (streamKey s) 32) (streamCounter s)
          (readBytes (byteView s.mem) (streamNonce s) 12))[i]'(within.trans_le (Nat.min_le_left _ _))).toBitVec
  src : sourceBase out = sourceBase s
  dst : targetBase out = targetBase s
  count : streamLength out = streamLength s
  key : streamKey out = streamKey s
  nonce : streamNonce out = streamNonce s
  counter : streamCounter out = streamCounter s + 1
  stack : out.regs.get .rsp = s.regs.get .rsp
  live : out.stopped = false
  pc : out.rip = s.rip + (if streamLength s < 64 then 100#64 else 63#64)
  exterior : ∀ a, outsideScratch s a → chunkLength s ≤ (a - targetBase s).toNat →
    (byteView out.mem).cells a = (byteView s.mem).cells a

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem copy_chunk (s : Cpu) (entry : StreamEntry s) (positive : 0 < streamLength s) :
    ChunkResult s (copiedChunk s) := by
  let g := execute inputGuard s
  let out := runSlice g
  have ⟨pc, mem, regs, _⟩ := guard_state_eq s entry positive
  change g.rip = _ at pc
  change g.mem = _ at mem
  change g.regs = _ at regs
  have run := iteration_effect g (iteration_from_guard entry positive)
  have keep (r : GPR) (a : r ≠ .rax) (c : r ≠ .rcx) (d : r ≠ .rdi) (e : r ≠ .rsi)
      (f : r ≠ .rdx) (h : r ≠ .r12) : out.regs.get r = s.regs.get r :=
    (run.regs r a c d e f h).trans (congrArg (·.get r) regs)
  have shape : sourceBase g = sourceBase s ∧ targetBase g = targetBase s ∧
      streamLength g = streamLength s ∧ streamKey g = streamKey s ∧ streamNonce g = streamNonce s ∧
      streamCounter g = streamCounter s ∧ g.regs.get .rsp = s.regs.get .rsp := by
    simp [sourceBase, targetBase, streamLength, streamKey, streamNonce, streamCounter, regs]
  obtain ⟨src, dst, count, key, nonce, ctr, sp⟩ := shape
  change ChunkResult s out
  refine ⟨?_, keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    congrArg BitVec.toNat (keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
    keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    run.counter.trans (congrArg (· + (1 : UInt32)) ctr), run.stack.trans sp, run.live, ?_, ?_⟩
  · intro i hi
    have wrote := run.output i (by simpa only [chunkLength, count] using hi)
    simpa only [src, dst, mem, key, nonce, ctr] using wrote
  · rw [run.pc, pc, count]
    split <;> simp [BitVec.add_assoc, *]
  · intro addr scratch output
    have outside : 8 ≤ (addr - callStack g).toNat := by
      unfold callStack
      rw [sp]
      exact scratch.2
    have known := run.exterior addr (by rw [sp]; exact scratch.1) outside
      (by simpa only [chunkLength, count, dst] using output)
    simpa only [mem] using known

structure FullChunk (s out : Cpu) : Prop where
  mem : out.mem = (copiedChunk s).mem
  src : sourceBase out = atByte (sourceBase s) 64
  dst : targetBase out = atByte (targetBase s) 64
  count : streamLength out = streamLength s - 64
  key : streamKey out = streamKey s
  nonce : streamNonce out = streamNonce s
  counter : streamCounter out = streamCounter s + 1
  stack : out.regs.get .rsp = s.regs.get .rsp
  live : out.stopped = false
  pc : out.rip = s.rip

theorem advance_chunk (s : Cpu) (entry : StreamEntry s) (full : 64 ≤ streamLength s) :
    FullChunk s (advancedChunk s) := by
  let copied := copiedChunk s
  let out := advancedChunk s
  have run : ChunkResult s copied := copy_chunk s entry (by omega)
  have back : copied.rip - 63#64 = s.rip := by
    rw [run.pc, if_neg (by omega), BitVec.add_sub_cancel]
  have step : Advance copied out := advance_effect copied run.live
    (by rw [run.count]; exact full) (by rw [back]; exact entry.code.loop)
  have kept (r : GPR) (a : r ≠ .r13) (b : r ≠ .r14) (c : r ≠ .r15) := step.kept r a b c
  refine ⟨step.mem, ?_, ?_, ?_, ?_, ?_, ?_, ?_, step.live, step.pc.trans back⟩
  · exact step.source.trans (congrArg (· + 64#64) run.src)
  · exact step.target.trans (congrArg (· + 64#64) run.dst)
  · rw [step.count, run.count]
  · exact (kept _ (by decide) (by decide) (by decide)).trans run.key
  · exact (kept _ (by decide) (by decide) (by decide)).trans run.nonce
  · change UInt32.ofBitVec ((out.regs.get .r12).setWidth 32) = _
    rw [kept _ (by decide) (by decide) (by decide)]
    exact run.counter
  · exact (kept _ (by decide) (by decide) (by decide)).trans run.stack

theorem FullChunk.exterior {s out : Cpu} (moved : FullChunk s out) (run : ChunkResult s (copiedChunk s))
    (a : Val) (scratch : outsideScratch s a) (outside : chunkLength s ≤ (a - targetBase s).toNat) :
    (byteView out.mem).cells a = (byteView s.mem).cells a := by
  rw [moved.mem]
  exact run.exterior a scratch outside

private theorem distance_of_disjoint (p base : Val) (n : Nat) (apart : ∀ j < n, p ≠ atByte base j) :
    n ≤ (p - base).toNat := by
  by_contra! near
  exact apart _ near (address_reconstruct base p).symm

theorem FullChunk.keeps_bytes {s out : Cpu} (moved : FullChunk s out) (run : ChunkResult s (copiedChunk s))
    (p : Val) (n : Nat) (data : immutable s p n) :
    ∀ i < n, (byteView out.mem).cells (atByte p i) = (byteView s.mem).cells (atByte p i) := by
  intro i hi
  apply moved.exterior run _ (data.1 i hi)
  apply distance_of_disjoint
  intro j hj
  exact data.2 i hi j (hj.trans_le (Nat.min_le_right _ _))

set_option maxHeartbeats 4900000 in
theorem FullChunk.entry {s t : Cpu} (moved : FullChunk s t) (run : ChunkResult s (copiedChunk s))
    (entry : StreamEntry s) : StreamEntry t := by
  have layout : literals t = literals s := by
    unfold literals constantAddress callTarget guardState
    change (t.rip + 5#64 - 432#64) + 0x480#64 = _
    rw [moved.pc]
    rfl
  have stack (a : Val) : outsideScratch t a ↔ outsideScratch s a := by
    simp only [outsideScratch, callStack, moved.stack]
  have shift (p : Val) (n : Nat) (data : immutable s p n) : immutable t p n := by
    refine ⟨fun i hi => (stack _).2 (data.1 i hi), ?_⟩
    intro i hi j hj
    rw [moved.count] at hj
    rw [moved.dst, atByte_add]
    exact data.2 i hi _ (by omega)
  refine ⟨by rw [moved.pc]; exact entry.code, moved.live, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [layout, ← entry.constant, readMem128_reference, readMem128_reference]
    have saved := moved.keeps_bytes run (literals s) 16 entry.literals
    have read (a : Nat) (ha : a = 0 ∨ a = 8) :
        (byteView t.mem).read64 (atByte (literals s) a) = (byteView s.mem).read64 (atByte (literals s) a) := by
      apply read64_eq_of_cells
      intro j
      have := j.isLt
      change (byteView t.mem).cells (atByte (atByte (literals s) a) j.val) =
        (byteView s.mem).cells (atByte (atByte (literals s) a) j.val)
      rw [atByte_add]
      exact saved _ (by omega)
    have lo := read 0 (Or.inl rfl)
    have hi := read 8 (Or.inr rfl)
    change (byteView t.mem).read64 (literals s + 0#64) = (byteView s.mem).read64 (literals s + 0#64) at lo
    rw [BitVec.add_zero] at lo
    change (byteView t.mem).read64 (literals s + 8#64) = (byteView s.mem).read64 (literals s + 8#64) at hi
    rw [lo, hi]
  · rw [moved.key]; exact shift _ _ entry.key
  · rw [moved.nonce]; exact shift _ _ entry.nonce
  · rw [layout]; exact shift _ _ entry.literals
  · refine ⟨?_, ?_⟩
    · intro i hi
      rw [moved.count] at hi
      rw [moved.src, atByte_add]
      exact (stack _).2 (entry.source.1 _ (by omega))
    · intro i hi j hj
      rw [moved.count] at hi hj
      rw [moved.src, moved.dst, atByte_add, atByte_add]
      exact entry.source.2 _ (by omega) _ (by omega)
  · intro i hi
    rw [moved.count] at hi
    rw [moved.dst, atByte_add]
    exact (stack _).2 (entry.target _ (by omega))

private theorem next_distance (a b : Val) (n : Nat) (full : 64 ≤ n)
    (away : n ≤ (a - b).toNat) : n - 64 ≤ (a - atByte b 64).toNat := by
  have limit := (a - b).isLt
  have e : a - atByte b 64 = a - b - 64#64 := by
    simp only [atByte, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.add_assoc]
  rw [e, BitVec.toNat_sub]
  change n - 64 ≤ (2 ^ 64 - 64 + (a - b).toNat) % 2 ^ 64
  have sum : 2 ^ 64 - 64 + (a - b).toNat = (a - b).toNat - 64 + 2 ^ 64 := by omega
  rw [sum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem earlier_byte (p : Val) (n i : Nat) (fits : n < 2 ^ 64) (inside : i < 64) :
    n - 64 ≤ (atByte p i - atByte p 64).toNat := by
  simp only [atByte, Crypto.ARM64.Imported.bv_add_sub_add_left, BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
  change n - 64 ≤ (2 ^ 64 - 64 + i) % 2 ^ 64
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem same_read {m t : Arm64.Memory} (base : Val) (n : Nat)
    (same : ∀ i < n, t.cells (atByte base i) = m.cells (atByte base i)) :
    readBytes t base n = readBytes m base n := by
  apply Vector.ext
  intro i hi
  have cell := same i hi
  simp only [atByte] at cell
  simp only [readBytes, Vector.getElem_ofFn, Arm64.Memory.read8, cell]

structure StreamResult (s out : Cpu) : Prop where
  bytes : ∀ i, i < streamLength s →
    (byteView out.mem).read8 (atByte (targetBase s) i) =
      (byteView s.mem).read8 (atByte (sourceBase s) i) ^^^
        ((Crypto.Reference.chacha20Block (readBytes (byteView s.mem) (streamKey s) 32)
          (streamCounter s + UInt32.ofNat (i / 64)) (readBytes (byteView s.mem) (streamNonce s) 12))[i % 64]'(by omega)).toBitVec
  stack : out.regs.get .rsp = s.regs.get .rsp
  live : out.stopped = false
  pc : out.rip = s.rip + 100#64
  exterior : ∀ a, outsideScratch s a → streamLength s ≤ (a - targetBase s).toNat →
    (byteView out.mem).cells a = (byteView s.mem).cells a

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5400000 in
theorem stream_body (fuel : Nat) (s : Cpu)
    (count : fuel = (streamLength s + 63) / 64) (entry : StreamEntry s) :
    StreamResult s (runChunks fuel s) := by
  induction fuel generalizing s with
  | zero =>
    have empty : streamLength s = 0 := by omega
    obtain ⟨pc, mem, regs, live⟩ := guard_effect s entry.live entry.code.exit
    rw [if_pos empty] at pc
    refine ⟨?_, congrArg (·.get .rsp) regs, live, pc, ?_⟩
    · intro i hi
      omega
    · intro a _ _
      change (byteView (execute inputGuard s).mem).cells a = _
      rw [mem]
  | succ fuel ih =>
    have pos : 0 < streamLength s := by omega
    have run := copy_chunk s entry pos
    by_cases short : streamLength s < 64
    · have width : chunkLength s = streamLength s := Nat.min_eq_right (by omega)
      rw [runChunks, if_pos short]
      change StreamResult s (copiedChunk s)
      refine ⟨?_, run.stack, run.live, by rw [run.pc, if_pos short], ?_⟩
      · intro i hi
        have first := run.bytes i (by rwa [width])
        have low : i < 64 := by omega
        simpa only [Nat.div_eq_of_lt low, Nat.mod_eq_of_lt low, show UInt32.ofNat 0 = 0 from rfl,
          UInt32.add_zero] using first
      · intro a scratch outside
        exact run.exterior a scratch (by rwa [width])
    · have full : 64 ≤ streamLength s := by omega
      have width : chunkLength s = 64 := Nat.min_eq_left full
      let next := advancedChunk s
      have moved : FullChunk s next := advance_chunk s entry full
      have shorter : fuel = (streamLength next + 63) / 64 := by rw [moved.count]; omega
      have tail := ih next shorter (moved.entry run entry)
      have away (a : Val) : outsideScratch next a ↔ outsideScratch s a := by
        simp only [outsideScratch, callStack, moved.stack]
      rw [runChunks, if_neg short]
      change StreamResult s (runChunks fuel next)
      refine ⟨?_, tail.stack.trans moved.stack, tail.live, tail.pc.trans (congrArg (· + 100#64) moved.pc), ?_⟩
      · intro i hi
        by_cases first : i < 64
        · have saved := tail.exterior (atByte (targetBase s) i) ((away _).2 (entry.target i hi))
            (by rw [moved.count, moved.dst]; exact earlier_byte _ _ _ (s.regs.get .r15).isLt first)
          rw [read8_of_cell _ saved, moved.mem]
          have result := run.bytes i (by rwa [width])
          simpa only [Nat.div_eq_of_lt first, Nat.mod_eq_of_lt first,
            show UInt32.ofNat 0 = 0 from rfl, UInt32.add_zero] using result
        · let j := i - 64
          have jFit : j < streamLength next := by rw [moved.count]; omega
          have idx : 64 + j = i := by omega
          have off : j % 64 = i % 64 := by dsimp [j]; omega
          have block : j / 64 + 1 = i / 64 := by dsimp [j]; omega
          have result := tail.bytes j jFit
          have key : readBytes (byteView next.mem) (streamKey next) 32 = readBytes (byteView s.mem) (streamKey s) 32 := by
            rw [moved.key]
            exact same_read _ _ (moved.keeps_bytes run _ _ entry.key)
          have nonce : readBytes (byteView next.mem) (streamNonce next) 12 =
              readBytes (byteView s.mem) (streamNonce s) 12 := by
            rw [moved.nonce]
            exact same_read _ _ (moved.keeps_bytes run _ _ entry.nonce)
          have source := moved.keeps_bytes run _ _ entry.source i hi
          have counter : streamCounter next + UInt32.ofNat (j / 64) = streamCounter s + UInt32.ofNat (i / 64) := by
            rw [moved.counter, ← block, UInt32.ofNat_add, UInt32.add_assoc]
            exact congrArg (streamCounter s + ·) (UInt32.add_comm _ _)
          rw [moved.src, moved.dst, atByte_add, atByte_add, idx, read8_of_cell _ source, key, nonce, counter] at result
          simpa only [off] using result
      · intro a scratch outside
        have tailOutside : streamLength next ≤ (a - targetBase next).toNat := by
          rw [moved.count, moved.dst]
          exact next_distance _ _ _ full outside
        rw [tail.exterior a ((away _).2 scratch) tailOutside]
        exact moved.exterior run a scratch (by rw [width]; exact full.trans outside)

end Crypto.ChaCha20.X86_64
