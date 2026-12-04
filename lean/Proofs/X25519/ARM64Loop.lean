import Proofs.X25519.ARM64Round

namespace Crypto.X25519.Ladder.ARM64

open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Baseline (Region)

structure LoopStart (base : BitVec 64) (scalar : Nat) (i : Fin 255) (previous : Bool)
    (s : Arm64.State) : Prop where
  pc : s.pc = base + 128#64
  counter : s.readReg64 .x21 = BitVec.ofNat 64 i.val
  previousBit : s.readReg64 .x22 = BitVec.ofNat 64 previous.toNat
  ready : WorkReady base s
  swapCode : swapCodeLoaded base s
  stack : (⟨s.sp, 512⟩ : Region).Valid
  readable : ∀ j : Fin 4, s.mem.canRead (s.sp + BitVec.ofNat 64 (8 * j.val)) 8 = true
  scalarWords : ∀ j : Fin 4, s.mem.read64 (s.sp + BitVec.ofNat 64 (8 * j.val)) =
    scalarLimb scalar j.val

private theorem slotIndex_bound (i : Fin 255) : i.val / 64 < 4 := by
  have fit := i.isLt
  omega

private theorem RoundRun.word_cells {base : BitVec 64} {s out : Arm64.State} {scalar : Nat}
    {i : Fin 255} {previous : Bool} (round : RoundRun base s out scalar i previous) (j : Fin 4) :
    CellsOnRange out.mem s.mem (s.sp + BitVec.ofNat 64 (8 * j.val)) 8 := by
  intro byte h
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact round.scalarCells _ (by have := j.isLt; omega)

inductive LoopRun (base : BitVec 64) (scalar : Nat) :
    Nat → Bool → Arm64.State → Bool → Arm64.State → Prop where
  | last {previous : Bool} {s out : Arm64.State}
      (round : RoundRun base s out scalar 0 previous) :
      LoopRun base scalar 0 previous s (scalar.testBit 0) out
  | more {n : Nat} {previous last : Bool} {s middle out : Arm64.State} (bound : n + 1 < 255)
      (round : RoundRun base s middle scalar ⟨n + 1, bound⟩ previous)
      (rest : LoopRun base scalar n (scalar.testBit (n + 1)) middle last out) :
      LoopRun base scalar (n + 1) previous s last out

theorem LoopRun.refines {base : BitVec 64} {scalar n : Nat} {s out : Arm64.State} {previous last : Bool}
    (run : LoopRun base scalar n previous s last out) :
    project (fieldImage out.mem out.sp).residues last =
      ladderRemaining scalar ((fieldImage s.mem s.sp).residues .u) (n + 1)
        (project (fieldImage s.mem s.sp).residues previous) := by
  induction run with
  | last round =>
    exact round.ladder.trans (advance_reference (n := 0) rfl rfl).symm.symm
  | more bound round rest ih =>
    exact ih.trans (advance_reference round.coordinate round.ladder)

theorem LoopRun.keeps_stack {base : BitVec 64} {scalar n : Nat} {s out : Arm64.State}
    {previous last : Bool} (run : LoopRun base scalar n previous s last out) :
    out.sp = s.sp := by
  induction run with
  | last round => exact round.sp
  | more _ round _ ih => exact ih.trans round.sp

theorem LoopRun.keeps_destination {base : BitVec 64} {scalar n : Nat} {s out : Arm64.State}
    {previous last : Bool} (run : LoopRun base scalar n previous s last out) :
    out.readReg64 .x20 = s.readReg64 .x20 := by
  induction run with
  | last round => exact round.destination
  | more _ round _ ih => exact ih.trans round.destination

theorem LoopRun.keeps_code {base : BitVec 64} {scalar n : Nat} {s out : Arm64.State}
    {previous last : Bool} (run : LoopRun base scalar n previous s last out)
    (p : Arm64.Program) (loaded : p.CodeLoaded s.mem) :
    p.CodeLoaded out.mem := by
  induction run with
  | last round => exact round.code p loaded
  | more _ round _ ih => exact ih (round.code p loaded)

theorem LoopRun.keeps_cells {base : BitVec 64} {scalar n : Nat} {s out : Arm64.State}
    {previous last : Bool} (run : LoopRun base scalar n previous s last out) (p : BitVec 64)
    (fields : ∀ slot : Slot, 32 ≤ (p - (s.sp + BitVec.ofNat 64 slot.offset)).toNat)
    (privateStack : 64 ≤ (p - (s.sp - 64#64)).toNat) :
    out.mem.cells p = s.mem.cells p := by
  induction run with
  | last round => exact round.cellsOutside p fields privateStack
  | more _ round _ ih =>
    exact (ih (by simpa only [round.sp] using fields)
      (by simpa only [round.sp] using privateStack)).trans (round.cellsOutside p fields privateStack)

theorem LoopRun.keeps_read {base : BitVec 64} {scalar n : Nat} {s out : Arm64.State}
    {previous last : Bool} (run : LoopRun base scalar n previous s last out)
    (p : BitVec 64) (nBytes : Nat) (read : s.mem.canRead p nBytes = true) :
    out.mem.canRead p nBytes = true := by
  induction run with
  | last round => exact round.reads p nBytes read
  | more _ round _ ih => exact ih (round.reads p nBytes read)

theorem LoopRun.keeps_write {base : BitVec 64} {scalar n : Nat} {s out : Arm64.State}
    {previous last : Bool} (run : LoopRun base scalar n previous s last out)
    (p : BitVec 64) (nBytes : Nat) : out.mem.canWrite p nBytes = s.mem.canWrite p nBytes := by
  induction run with
  | last round => exact round.writes p nBytes
  | more _ round _ ih => exact ih.trans (round.writes p nBytes)

private theorem ascending_word (n : Nat) (fit : n < 255) :
    BitVec.ofNat 64 (n + 1) - 1#64 = BitVec.ofNat 64 n := by
  have identity : n + 1 < 2 ^ 64 := by omega
  apply BitVec.eq_of_toNat_eq
  have bound : n < 2 ^ 64 := by omega
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt identity, Nat.mod_eq_of_lt bound]
  change (2 ^ 64 - 1 + (n + 1)) % 2 ^ 64 = n
  have regroup : 2 ^ 64 - 1 + (n + 1) = n + 2 ^ 64 := by omega
  rw [regroup, Nat.add_mod_right, Nat.mod_eq_of_lt bound]

private theorem next_round {base : BitVec 64} {scalar n : Nat} {s out : Arm64.State} {previous : Bool}
    (bound : n + 1 < 255)
    (began : LoopStart base scalar ⟨n + 1, bound⟩ previous s)
    (round : RoundRun base s out scalar ⟨n + 1, bound⟩ previous) :
    LoopStart base scalar ⟨n, by omega⟩ (scalar.testBit (n + 1)) out := by
  refine ⟨?_, ?_, round.previousBit, round.ready, round.swapCode, ?_, ?_, ?_⟩
  · have positive : 0 < n + 1 := by omega
    simpa only [if_pos positive] using round.pc
  · exact round.nextIndex.trans (ascending_word n (by omega))
  · rw [round.sp]
    exact began.stack
  · intro j
    rw [round.sp, canRead_cells_eq _ _ _ _ (round.word_cells j)]
    exact began.readable j
  · intro j
    rw [round.sp]
    exact (read64_eq_of_cells _ (fun k => round.word_cells j k.val k.isLt)).trans (began.scalarWords j)

theorem run_ladder_loop {base : BitVec 64} (scalar n : Nat) (bound : n < 255) (previous : Bool) (s : Arm64.State)
    (start : LoopStart base scalar ⟨n, bound⟩ previous s) :
    ∃ out last, LoopRun base scalar n previous s last out ∧ WorkReady base out ∧
      swapCodeLoaded base out ∧ out.pc = base + 484#64 ∧
      out.sp = s.sp ∧ out.readReg64 .x22 = BitVec.ofNat 64 last.toNat := by
  induction n generalizing previous s with
  | zero =>
    let i : Fin 255 := ⟨0, bound⟩
    have input : s.mem.canRead (limbAddress s i.val) 8 = true := start.readable ⟨i.val / 64, slotIndex_bound i⟩
    have word : s.mem.read64 (limbAddress s i.val) = scalarLimb scalar (i.val / 64) :=
      start.scalarWords ⟨i.val / 64, slotIndex_bound i⟩
    obtain ⟨out, final⟩ := run_round scalar i previous start.pc start.ready start.swapCode start.stack
      start.counter start.previousBit input word
    exact ⟨out, scalar.testBit 0, .last final, final.ready, final.swapCode, final.pc, final.sp, final.previousBit⟩
  | succ n rest =>
    let i : Fin 255 := ⟨n + 1, bound⟩
    have input : s.mem.canRead (limbAddress s i.val) 8 = true := start.readable ⟨i.val / 64, slotIndex_bound i⟩
    have word : s.mem.read64 (limbAddress s i.val) = scalarLimb scalar (i.val / 64) :=
      start.scalarWords ⟨i.val / 64, slotIndex_bound i⟩
    obtain ⟨mid, first⟩ := run_round scalar i previous start.pc start.ready start.swapCode start.stack
      start.counter start.previousBit input word
    obtain ⟨out, last, run, ready, swapCode, pc, sp, bit⟩ :=
      rest (by omega) (scalar.testBit (n + 1)) mid (next_round bound start first)
    exact ⟨out, last, .more bound first run, ready, swapCode, pc, sp.trans first.sp, bit⟩

end Crypto.X25519.Ladder.ARM64
