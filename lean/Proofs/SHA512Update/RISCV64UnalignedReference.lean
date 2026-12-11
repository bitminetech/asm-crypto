import Proofs.SHA512Update.RISCV64UnalignedTail

namespace Crypto.SHA512Update.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.SHA512Blocks.RISCV64
  (Subcall returned snapshot argumentBlocks gated admitted_inputs admitted_count runCompressor_outside outsideFrame localBase)
open Crypto.Reference.SHA512Block (Block State)
open Crypto.Reference.SHA512Blocks (readState compressBlocks readBlocks sha512Blocks)
open Crypto.ARM64.Imported (write64_cells_outside read8_of_cell)
open Crypto.ChaCha20 (readBytes)

def contextChain (s : CPU) : State := readState (readBytes s.mem (s.reg 8#5) 64)

private theorem captureByte (m : Arm64.Memory) (p : Addr) (n : Nat) (i : Fin n) :
    (readBytes m p n)[i.val].toBitVec = m.read8 (p + BitVec.ofNat 64 i.val) := by
  simp only [readBytes, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec]

private theorem readBytes_eq {before after : Arm64.Memory} {src dst : Addr} {n : Nat}
    (each : ∀ i < n, after.read8 (dst + BitVec.ofNat 64 i) = before.read8 (src + BitVec.ofNat 64 i)) :
    readBytes after dst n = readBytes before src n := by
  apply Vector.ext
  intro i h
  apply UInt8.toBitVec_inj.mp
  simp only [readBytes, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec]
  exact each i h

private theorem context_word (s : CPU) (i : Fin 8) :
    (contextChain s).words.get i = s.mem.read64 (s.reg 8#5 + wordOffset i.val) :=
  Crypto.SHA512Blocks.state_read64 s.mem (s.reg 8#5) (readBytes s.mem (s.reg 8#5) 64)
    (fun k => (captureByte s.mem (s.reg 8#5) 64 k).symm) i

private theorem state_ext {x y : State} (each : ∀ i : Fin 8, x.words.get i = y.words.get i) : x = y := by
  cases x
  cases y
  simp only [State.mk.injEq]
  exact ⟨each 0, each 1, each 2, each 3, each 4, each 5, each 6, each 7⟩

private theorem context_apart (p : Addr) (i : Fin 64) :
    128 ≤ (p + BitVec.ofNat 64 i.val - (p + 72#64)).toNat := by
  rw [show p + BitVec.ofNat 64 i.val - (p + 72#64) = BitVec.ofNat 64 i.val - 72#64 by bv_omega]
  revert i
  decide +kernel

structure SlowMemory (s : CPU) : Prop where
  countApart : ∀ i < 200, 8 ≤ (s.reg 8#5 + BitVec.ofNat 64 i - (s.reg 2#5 + 104#64)).toNat

private theorem slow_entered_preserves {base : Addr} {s : CPU} (g : SlowRound base s) (p : Addr)
    (count : 8 ≤ (p - (s.reg 2#5 + 104#64)).toNat)
    (buffer : 128 ≤ (p - (s.reg 8#5 + 72#64)).toNat) :
    (slowEntered s).mem.cells p = s.mem.cells p := by
  have fx := (slow_copy_effect g).1
  have mem : (slowEntered s).mem = (slowPrepared s).mem.write64 ((slowPrepared s).reg 2#5 + 104#64) 1#64 :=
    BufferSite.unaligned.entry_memory (slowPrepared s)
  rw [mem, fx.stack]
  exact (write64_cells_outside _ _ _ _ count).trans (fx.outside p buffer)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem slow_captured {base : Addr} {s : CPU} (g : SlowRound base s) (view : SlowMemory s) :
    (snapshot (slowEntered s) 1#64).state = readBytes s.mem (s.reg 8#5) 64 ∧
      (snapshot (slowEntered s) 1#64).data = readBytes s.mem (s.reg 9#5) 128 := by
  obtain ⟨copy, pc⟩ := slow_copy_effect g
  have entry := BufferSite.unaligned.enter_effect pc
  have hash : (slowEntered s).reg 10#5 = s.reg 8#5 := entry.context.trans copy.context
  have data : (slowEntered s).reg 11#5 = s.reg 8#5 + 72#64 :=
    entry.data.trans (congrArg (· + 72#64) copy.context)
  have mem : (slowEntered s).mem = (slowPrepared s).mem.write64 ((slowPrepared s).reg 2#5 + 104#64) 1#64 :=
    BufferSite.unaligned.entry_memory (slowPrepared s)
  constructor
  · change readBytes (slowEntered s).mem ((slowEntered s).reg 10#5) 64 = _
    rw [hash]
    apply readBytes_eq
    intro i fit
    exact read8_of_cell _ (slow_entered_preserves g _ (view.countApart i (by omega))
      (context_apart _ ⟨i, fit⟩))
  · have equality : readBytes (slowEntered s).mem (s.reg 8#5 + 72#64) 128 = readBytes s.mem (s.reg 9#5) 128 := by
      apply readBytes_eq
      intro j hj
      rw [mem, copy.stack]
      have cell := write64_cells_outside (slowPrepared s).mem (s.reg 2#5 + 104#64)
        (s.reg 8#5 + 72#64 + BitVec.ofNat 64 j) 1#64 (by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          exact view.countApart (72 + j) (by omega))
      exact (read8_of_cell _ cell).trans (copy.copied j hj)
    change readBytes (slowEntered s).mem ((slowEntered s).reg 11#5) 128 = _
    rw [data]
    exact equality

theorem slow_round_chain {base : Addr} {s : CPU} (g : SlowRound base s) (view : SlowMemory s) :
    contextChain (slowNext s) =
      compressBlocks (contextChain s) (readBlocks (readBytes s.mem (s.reg 9#5) 128).toArray 1) := by
  obtain ⟨copy, pc⟩ := slow_copy_effect g
  have entry := BufferSite.unaligned.enter_effect pc
  have hash : (slowEntered s).reg 10#5 = s.reg 8#5 := entry.context.trans copy.context
  obtain ⟨hashBytes, dataBytes⟩ := slow_captured g view
  have output := slow_control_effect g
  apply state_ext
  intro i
  have native := (g.compress.compressor.reference i).2
  have ref : (slowReturned s).mem.read64 ((slowEntered s).reg 10#5 + wordOffset i.val) =
      (sha512Blocks (readState (snapshot (slowEntered s) 1#64).state)
        (snapshot (slowEntered s) 1#64).data.toArray 1).2.words.get i := native
  rw [context_word, output.context, output.memory, ← hash, ref, hashBytes, dataBytes]
  rfl

private theorem singleton_outside {s : CPU} (g : Subcall s 1#64) {p : Addr}
    (frame : outsideFrame s p) (digest : 64 ≤ (p - s.reg 10#5).toNat) :
    (returned s 1).mem.cells p = s.mem.cells p := by
  let blocks := argumentBlocks (snapshot s 1#64)
  have size : blocks.length = 1 := Crypto.Reference.SHA512Blocks.readBlocks_length _ _
  have fit : blocks.length < 2^64 := by rw [size]; decide
  have safe := runCompressor_outside s blocks fit (admitted_inputs g.operands) (admitted_count g.operands)
    p frame digest
  rw [size] at safe
  exact safe

attribute [local irreducible] returned

set_option maxRecDepth 8192 in
theorem slow_round_outside {base : Addr} {s : CPU} (g : SlowRound base s) (p : Addr)
    (frame : 752 ≤ (p - (s.reg 2#5 - 752#64)).toNat) (count : 8 ≤ (p - (s.reg 2#5 + 104#64)).toNat)
    (chain : 64 ≤ (p - s.reg 8#5).toNat) (buffer : 128 ≤ (p - (s.reg 8#5 + 72#64)).toNat) :
    (slowNext s).mem.cells p = s.mem.cells p := by
  obtain ⟨copy, pc⟩ := slow_copy_effect g
  have args := BufferSite.unaligned.enter_effect pc
  have stk : (slowEntered s).reg 2#5 = s.reg 2#5 := args.stack.trans copy.stack
  have hash : (slowEntered s).reg 10#5 = s.reg 8#5 := args.context.trans copy.context
  have safe : outsideFrame (slowEntered s) p := by
    change 752 ≤ (p - ((slowEntered s).reg 2#5 - 752#64)).toNat
    rwa [stk]
  have safeHash : 64 ≤ (p - (slowEntered s).reg 10#5).toNat := by rwa [hash]
  have native : Subcall (slowEntered s) 1#64 := g.compress.compressor
  have framed : (slowReturned s).mem.cells p = (slowEntered s).mem.cells p :=
    singleton_outside (s := slowEntered s) native (p := p) safe safeHash
  have next : (slowNext s).mem.cells p = (slowReturned s).mem.cells p :=
    congrArg (fun m : Arm64.Memory => m.cells p) (slow_control_effect g).memory
  have copied : (slowEntered s).mem.cells p = s.mem.cells p := slow_entered_preserves g p count buffer
  exact next.trans (framed.trans copied)

def slowBlocks (s : CPU) (n : Nat) : List Block :=
  (List.range n).flatMap fun i =>
    readBlocks (readBytes s.mem (s.reg 9#5 + BitVec.ofNat 64 (128 * i)) 128).toArray 1

structure OutsideSlow (s : CPU) (p : Addr) : Prop where
  frame : 752 ≤ (p - (s.reg 2#5 - 752#64)).toNat
  count : 8 ≤ (p - (s.reg 2#5 + 104#64)).toNat
  chain : 64 ≤ (p - s.reg 8#5).toNat
  buffer : 128 ≤ (p - (s.reg 8#5 + 72#64)).toNat

structure SlowRoundsEffect (s out : CPU) (n : Nat) : Prop where
  chain : contextChain out = compressBlocks (contextChain s) (slowBlocks s n)
  stack : out.reg 2#5 = s.reg 2#5
  context : out.reg 8#5 = s.reg 8#5
  source : out.reg 9#5 = s.reg 9#5 + BitVec.ofNat 64 (128 * n)
  remaining : (out.reg 18#5).toNat = (s.reg 18#5).toNat - 128 * n
  outside : ∀ p, OutsideSlow s p → out.mem.cells p = s.mem.cells p

private theorem slow_blocks_succ (s : CPU) (n : Nat) :
    slowBlocks s (n + 1) = slowBlocks s n ++ readBlocks
      (readBytes s.mem (s.reg 9#5 + BitVec.ofNat 64 (128 * n)) 128).toArray 1 := by
  simp [slowBlocks, List.range_succ]

theorem slow_rounds_effect {base : Addr} {s : CPU} (n : Nat)
    (admitted : ∀ i < n, SlowRound base (slowRounds s i))
    (scratch : SlowMemory s)
    (payload : ∀ i < n, ∀ j : Fin 128, OutsideSlow s (s.reg 9#5 + BitVec.ofNat 64 (128 * i) + BitVec.ofNat 64 j.val)) :
    SlowRoundsEffect s (slowRounds s n) n := by
  induction n with
  | zero =>
    exact ⟨rfl, rfl, rfl, (BitVec.add_zero _).symm, (Nat.sub_zero _).symm, fun _ _ => rfl⟩
  | succ n ih =>
    let mid := slowRounds s n
    let out := slowNext mid
    have past := ih (fun i h => admitted i (by omega)) (fun i h => payload i (by omega))
    have plan := admitted n (by omega)
    have step := slow_control_effect plan
    have ptr : mid.reg 9#5 = s.reg 9#5 + BitVec.ofNat 64 (128 * n) := past.source
    have common : readBytes mid.mem (mid.reg 9#5) 128 =
        readBytes s.mem (s.reg 9#5 + BitVec.ofNat 64 (128 * n)) 128 := by
      rw [ptr]
      apply readBytes_eq
      intro j jlt
      exact read8_of_cell _ (past.outside _ (payload n (by omega) ⟨j, jlt⟩))
    have safe : SlowMemory mid := by
      constructor
      intro i hi
      rw [show mid.reg 8#5 = _ from past.context, show mid.reg 2#5 = _ from past.stack]
      exact scratch.countApart i hi
    have digest := slow_round_chain plan safe
    have chainEq : contextChain mid = _ := past.chain
    rw [common, chainEq] at digest
    have bytes : out.reg 9#5 = s.reg 9#5 + BitVec.ofNat 64 (128 * (n + 1)) := by
      rw [show out.reg 9#5 = _ from step.source, ptr, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    have remaining : (out.reg 18#5).toNat = (s.reg 18#5).toNat - 128 * (n + 1) := by
      rw [show out.reg 18#5 = _ from step.remaining, BitVec.toNat_sub_of_le (by exact plan.enough),
        show (mid.reg 18#5).toNat = _ from past.remaining]
      change (s.reg 18#5).toNat - 128 * n - 128 = _
      omega
    refine ⟨?_, step.stack.trans past.stack, step.context.trans past.context, bytes, remaining, ?_⟩
    · rw [slow_blocks_succ, compressBlocks, List.foldl_append]
      exact digest
    · intro p h
      have sp : mid.reg 2#5 = _ := past.stack
      have ctx : mid.reg 8#5 = _ := past.context
      have phys : OutsideSlow mid p := by
        constructor
        · rw [sp]; exact h.frame
        · rw [sp]; exact h.count
        · rw [ctx]; exact h.chain
        · rw [ctx]; exact h.buffer
      exact (slow_round_outside plan p phys.frame phys.count phys.chain phys.buffer).trans (past.outside p h)

end Crypto.SHA512Update.RISCV64
