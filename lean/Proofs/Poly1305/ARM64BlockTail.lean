import Proofs.Poly1305.ARM64Blocks
import Proofs.Poly1305.ARM64Replay
import Proofs.HMACSHA256.ARM64CopyLoop

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported

def tailCopyCode : Nat → List Arm64.Instr
  | 0 => []
  | n + 1 => tailCopyCode n ++ copyTailByte

structure TailPrefix (before out : Arm64.State) (n : Nat) : Prop where
  index : out.readReg64 .x9 = BitVec.ofNat 64 n
  pc : out.pc = if n < (before.readReg64 .x2).toNat then before.pc else before.pc + 20#64
  sp : out.sp = before.sp
  status : out.status = before.status
  source : out.readReg64 .x1 = before.readReg64 .x1
  count : out.readReg64 .x2 = before.readReg64 .x2
  registers : ∀ r ∈ stableBlockRegs, out.readReg64 r = before.readReg64 r
  bytes : ∀ i < n, out.mem.read8 (before.sp + BitVec.ofNat 64 i) =
    before.mem.read8 (before.readReg64 .x1 + BitVec.ofNat 64 i)
  frame : ∀ p, n ≤ (p - before.sp).toNat → out.mem.cells p = before.mem.cells p
  canRead : ∀ p w, before.mem.canRead p w = true → out.mem.canRead p w = true
  canWrite : ∀ p w, out.mem.canWrite p w = before.mem.canWrite p w

set_option maxHeartbeats 4200000 in
theorem copy_tail_prefix (s : Arm64.State) (n : Nat)
    (index : s.readReg64 .x9 = 0#64) (aligned : s.spAligned = true)
    (nonzero : 0 < (s.readReg64 .x2).toNat) (short : (s.readReg64 .x2).toNat < 16)
    (fits : n ≤ (s.readReg64 .x2).toNat)
    (apart : ∀ i < (s.readReg64 .x2).toNat, 16 ≤
      (s.readReg64 .x1 + BitVec.ofNat 64 i - s.sp).toNat)
    (source : ∀ i < (s.readReg64 .x2).toNat, s.mem.canRead (s.readReg64 .x1 + BitVec.ofNat 64 i) 1 = true)
    (target : ∀ i < 16, s.mem.canWrite (s.sp + BitVec.ofNat 64 i) 1 = true) :
    TailPrefix s (runDecoded (tailCopyCode n) s) n := by
  induction n with
  | zero =>
    refine ⟨index, by simp [tailCopyCode, runDecoded, nonzero], rfl, rfl, rfl, rfl, fun _ _ => rfl,
      fun i hi => (Nat.not_lt_zero i hi).elim, fun _ _ => rfl, fun _ _ h => h, fun _ _ => rfl⟩
  | succ n ih =>
    let mid := runDecoded (tailCopyCode n) s
    have before : TailPrefix s mid n := ih (by omega)
    let out := runDecoded copyTailByte mid
    have indexNat : (mid.readReg64 .x9).toNat = n := by
      rw [before.index, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have entry : TailCopyEntry mid := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simpa only [Arm64.State.spAligned, before.sp] using aligned
      · rw [indexNat, before.count]
        omega
      · rw [before.count]
        exact short
      · rw [before.source, before.index]
        exact before.canRead _ _ (source n (by omega))
      · rw [before.sp, before.index, before.canWrite]
        exact target n (by omega)
    obtain ⟨memory, advanced, pc, stack, live, src, cnt⟩ := copy_tail_byte mid entry
    have counter : out.readReg64 .x9 = BitVec.ofNat 64 (n + 1) := by
      rw [advanced, before.index, BitVec.ofNat_add]
    have nextNat : (mid.readReg64 .x9 + 1#64).toNat = n + 1 := by
      rw [← advanced, counter, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have finish : out.pc = if n + 1 < (s.readReg64 .x2).toNat then s.pc else s.pc + 20#64 := by
      rw [pc, nextNat, before.count, before.pc, if_pos (by omega : n < (s.readReg64 .x2).toNat)]
    have written : out.mem = mid.mem.write8 (s.sp + BitVec.ofNat 64 n)
        (mid.mem.read8 (s.readReg64 .x1 + BitVec.ofNat 64 n)) := by
      rw [memory, before.sp, before.source, before.index]
    simp only [tailCopyCode, run_append]
    refine ⟨counter, finish, stack.trans before.sp, live.trans before.status, src.trans before.source,
      cnt.trans before.count, fun r hr => (copy_tail_registers mid entry r hr).trans (before.registers r hr), ?_, ?_, ?_, ?_⟩
    · intro i inside
      by_cases last : i = n
      · subst i
        rw [written, read8_write8, if_pos rfl]
        exact read8_of_cell _ (before.frame _ (by have h := apart n (by omega); omega))
      · rw [written, read8_write8, if_neg ?_]
        · exact before.bytes i (by omega)
        · intro same
          have offsets : BitVec.ofNat 64 i = BitVec.ofNat 64 n := by
            simpa only [BitVec.add_right_inj] using same
          have eq := congrArg BitVec.toNat offsets
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)] at eq
          exact last eq
    · intro p outside
      rw [written, cells_write8_outside]
      · exact before.frame p (by omega)
      · intro same
        rw [same, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at outside
        omega
    · intro p w read
      rw [written]
      exact canRead_write8 _ _ _ _ _ (before.canRead _ _ read)
    · intro p w
      rw [written, canWrite_write8, before.canWrite]

abbrev blocksImage := routineImage blocksInstructions

private theorem clear_checked : checkStraightLine blocksImage 36 clearTail = true := by decide +kernel
private theorem tail_byte_checked : checkStraightLine blocksImage 44 copyTailByte = true := by decide +kernel
private theorem select_tail_checked : checkStraightLine blocksImage 64 selectTail = true := by decide +kernel

private theorem tail_code_allowed (n : Nat) : (tailCopyCode n).all localInstruction = true := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tailCopyCode, ih, checkStraightLine_permitted tail_byte_checked]

theorem copy_tail_replay {base : Word} (s : Arm64.State) (n : Nat)
    (pc : s.pc = base + 44#64) (loaded : (blocksImage base).CodeLoaded s.mem)
    (running : s.status = .Running)
    (index : s.readReg64 .x9 = 0#64) (aligned : s.spAligned = true)
    (nonzero : 0 < (s.readReg64 .x2).toNat) (short : (s.readReg64 .x2).toNat < 16)
    (fits : n ≤ (s.readReg64 .x2).toNat)
    (apart : ∀ i < (s.readReg64 .x2).toNat, 16 ≤
      (s.readReg64 .x1 + BitVec.ofNat 64 i - s.sp).toNat)
    (source : ∀ i < (s.readReg64 .x2).toNat, s.mem.canRead (s.readReg64 .x1 + BitVec.ofNat 64 i) 1 = true)
    (target : ∀ i < 16, s.mem.canWrite (s.sp + BitVec.ofNat 64 i) 1 = true) :
    ∃ trace, Replay (blocksImage base) s (tailCopyCode n) trace (runDecoded (tailCopyCode n) s) := by
  induction n with
  | zero => exact ⟨[], .nil s running⟩
  | succ n ih =>
    let mid := runDecoded (tailCopyCode n) s
    have before := copy_tail_prefix s n index aligned nonzero short (by omega) apart source target
    have after := copy_tail_prefix s (n + 1) index aligned nonzero short fits apart source target
    obtain ⟨left, earlier⟩ := ih (by omega)
    have here : mid.pc = base + 44#64 := by rw [before.pc, if_pos (by omega : n < (s.readReg64 .x2).toNat), pc]
    have code := earlier.keeps_code (tail_code_allowed n) loaded
    have later : (runDecoded copyTailByte mid).status = .Running := by
      simpa only [tailCopyCode, run_append, mid] using after.status.trans running
    obtain ⟨right, replay⟩ := fragment_replay tail_byte_checked here code later
    exact ⟨left ++ right, by simpa only [tailCopyCode, run_append] using earlier.append replay⟩

def prepareTailCode (n : Nat) : List Arm64.Instr := clearTail ++ tailCopyCode n ++ selectTail

theorem prepare_tail_allowed (n : Nat) : (prepareTailCode n).all localInstruction = true := by
  simp [prepareTailCode, checkStraightLine_permitted clear_checked, checkStraightLine_permitted select_tail_checked,
    tail_code_allowed n]

structure TailData (before out : Arm64.State) (n : Nat) : Prop where
  pc : out.pc = before.pc + 36#64
  sp : out.sp = before.sp
  source : out.readReg64 .x1 = before.sp
  count : out.readReg64 .x2 = 16#64
  status : out.status = before.status
  registers : ∀ r ∈ stableBlockRegs, out.readReg64 r = before.readReg64 r
  bytes : ∀ i < 16, out.mem.read8 (before.sp + BitVec.ofNat 64 i) =
    if i < n then before.mem.read8 (before.readReg64 .x1 + BitVec.ofNat 64 i) else 0#8
  frame : ∀ p, 16 ≤ (p - before.sp).toNat → out.mem.cells p = before.mem.cells p
  canRead : ∀ p w, before.mem.canRead p w = true → out.mem.canRead p w = true
  canWrite : ∀ p w, out.mem.canWrite p w = before.mem.canWrite p w

private theorem padded_words (s : Arm64.State) : paddedTail s =
    Crypto.HMACSHA256.ARM64.writeWords s.mem s.sp (fun _ => 0#64) 2 := by
  simp only [paddedTail, Crypto.HMACSHA256.ARM64.writeWords, Nat.reduceMul, BitVec.add_zero]
  rfl

private theorem padded_bytes (s : Arm64.State) (i : Nat) (fits : i < 16) :
    (paddedTail s).read8 (s.sp + BitVec.ofNat 64 i) = 0#8 := by
  let j : Fin 8 := ⟨i % 8, Nat.mod_lt _ (by decide)⟩
  have address : s.sp + BitVec.ofNat 64 i = (s.sp + BitVec.ofNat 64 (8 * (i / 8))) + BitVec.ofNat 64 j.val := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    dsimp [j]
    omega
  rw [padded_words, address, Crypto.HMACSHA256.ARM64.writeWords_byte _ _ _ 2 (i / 8) j (by omega) (by decide)]
  simp

set_option maxHeartbeats 4300000 in
theorem prepare_tail {base : Word} (s : Arm64.State)
    (pc : s.pc = base + 36#64) (loaded : (blocksImage base).CodeLoaded s.mem)
    (running : s.status = .Running) (aligned : s.spAligned = true)
    (nonzero : 0 < (s.readReg64 .x2).toNat) (short : (s.readReg64 .x2).toNat < 16)
    (clearLo : s.mem.canWrite s.sp 8 = true) (clearHi : s.mem.canWrite (s.sp + 8#64) 8 = true)
    (apart : ∀ i < (s.readReg64 .x2).toNat, 16 ≤
      (s.readReg64 .x1 + BitVec.ofNat 64 i - s.sp).toNat)
    (source : ∀ i < (s.readReg64 .x2).toNat, s.mem.canRead (s.readReg64 .x1 + BitVec.ofNat 64 i) 1 = true)
    (target : ∀ i < 16, s.mem.canWrite (s.sp + BitVec.ofNat 64 i) 1 = true) :
    let n := (s.readReg64 .x2).toNat
    let out := runDecoded (prepareTailCode n) s
    TailData s out n ∧ ∃ trace, Replay (blocksImage base) s (prepareTailCode n) trace out := by
  let n := (s.readReg64 .x2).toNat
  let cleared := runDecoded clearTail s
  let copied := runDecoded (tailCopyCode n) cleared
  let selected := runDecoded selectTail copied
  obtain ⟨memory, zero, stack, live, pcCleared⟩ := clear_tail s aligned clearLo clearHi
  change cleared.mem = _ at memory
  change cleared.sp = _ at stack
  have count : cleared.readReg64 .x2 = s.readReg64 .x2 :=
    clear_tail_registers s aligned clearLo clearHi .x2 (by simp)
  have start : cleared.readReg64 .x1 = s.readReg64 .x1 :=
    clear_tail_registers s aligned clearLo clearHi .x1 (by simp)
  have clearedRead (p : Word) (w : Nat) (h : s.mem.canRead p w = true) : cleared.mem.canRead p w = true := by
    rw [memory, padded_words]
    exact Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ 2 _ _ h
  have clearedWrite (p : Word) (w : Nat) : cleared.mem.canWrite p w = s.mem.canWrite p w := by
    rw [memory, padded_words, Crypto.HMACSHA256.ARM64.writeWords_canWrite]
  have pcAt : cleared.pc = base + 44#64 := by rw [pcCleared, pc, BitVec.add_assoc]; rfl
  have align : cleared.spAligned = true := by simpa only [Arm64.State.spAligned, stack] using aligned
  have separation : ∀ i < (cleared.readReg64 .x2).toNat, 16 ≤
      (cleared.readReg64 .x1 + BitVec.ofNat 64 i - cleared.sp).toNat := by rw [count, start, stack]; exact apart
  have input : ∀ i < (cleared.readReg64 .x2).toNat,
      cleared.mem.canRead (cleared.readReg64 .x1 + BitVec.ofNat 64 i) 1 = true := by
    rw [count, start]
    exact fun i hi => clearedRead _ _ (source i hi)
  have scratch : ∀ i < 16, cleared.mem.canWrite (cleared.sp + BitVec.ofNat 64 i) 1 = true := by
    intro i hi
    rw [stack, clearedWrite]
    exact target i hi
  have fit : n = (cleared.readReg64 .x2).toNat := by rw [count]
  have prefixResult : TailPrefix cleared copied n :=
    copy_tail_prefix cleared n zero align (by rwa [count]) (by rwa [count]) fit.le separation input scratch
  obtain ⟨ptr, length, bytes, sp, status, finalPC⟩ := select_tail copied
  have copiedPC : copied.pc = base + 64#64 := by
    rw [prefixResult.pc, ← fit, if_neg (Nat.lt_irrefl _), pcAt, BitVec.add_assoc]
    rfl
  have clearedLive : cleared.status = .Running := live.trans running
  obtain ⟨obs0, r0⟩ := fragment_replay clear_checked pc loaded clearedLive
  have loadedTail := r0.keeps_code (checkStraightLine_permitted clear_checked) loaded
  obtain ⟨obs1, r1⟩ := copy_tail_replay cleared n pcAt loadedTail clearedLive zero align
    (by rwa [count]) (by rwa [count]) fit.le separation input scratch
  obtain ⟨obs2, r2⟩ := fragment_replay select_tail_checked copiedPC
    (r1.keeps_code (tail_code_allowed n) loadedTail) (status.trans (prefixResult.status.trans clearedLive))
  have output : runDecoded (prepareTailCode n) s = selected := by simp only [prepareTailCode, run_append]; rfl
  change TailData s (runDecoded (prepareTailCode n) s) n ∧ _
  constructor
  swap
  · rw [output]
    exact ⟨obs0 ++ (obs1 ++ obs2), r0.append (r1.append r2)⟩
  rw [output]
  refine ⟨?_, sp.trans (prefixResult.sp.trans stack), ptr.trans (prefixResult.sp.trans stack), length,
    status.trans (prefixResult.status.trans live),
    fun r hr => (select_tail_registers copied r hr).trans ((prefixResult.registers r hr).trans
      (clear_tail_registers s aligned clearLo clearHi r (by simp [hr]))), ?_, ?_, ?_, ?_⟩
  · rw [finalPC, copiedPC, pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · intro i hi
    rw [bytes]
    have addr : s.sp = cleared.sp := stack.symm
    by_cases actual : i < n
    · rw [if_pos actual, addr, prefixResult.bytes i actual, start]
      apply read8_of_cell
      rw [memory, padded_words]
      exact Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ 2 _ (apart i actual)
    · rw [if_neg actual, addr]
      have keep := prefixResult.frame (cleared.sp + BitVec.ofNat 64 i) (by
        rw [address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega)
      rw [read8_of_cell _ keep, stack, memory]
      exact padded_bytes s i hi
  · intro p outside
    rw [bytes, prefixResult.frame p (by rw [stack]; omega), memory, padded_words]
    exact Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ 2 _ outside
  · intro p w grant
    rw [bytes]
    exact prefixResult.canRead _ _ (clearedRead _ _ grant)
  · intro p w
    rw [bytes, prefixResult.canWrite, clearedWrite]

end Crypto.Poly1305.ARM64
