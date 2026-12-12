import Proofs.Ed25519Sign.X86Entry
import Proofs.HMACSHA256.ARM64Memory
import Proofs.X86_64.Memory64

namespace Crypto.Ed25519.Sign.X86_64

open X86 Crypto.Baseline
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64 DataByte)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside read64_eq_of_cells)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Ed25519.PublicKey.X86_64 (fragmentPlacement_fromText observedDataGrants)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.SHA512Block.X86_64 (seedDecode)

def readR (i : Nat) : Instr :=
  ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := BitVec.ofNat 64 (64 + 8*i)}), 5⟩

def storeR (i : Nat) : Instr :=
  ⟨.mov .q (.mem {base := some .rbp, disp := BitVec.ofNat 64 (8*i)}) (.reg .rax), 4⟩

def setStatus : Instr := ⟨.mov .d (.reg .rax) (.imm 0#64), 5⟩

def copyWord (i : Nat) := [readR i, storeR i]

def copyR := (List.range 4).flatMap copyWord ++ [setStatus]

def copiedR (s : Cpu) := X86.run copyR s

def sourceR (s : Cpu) := s.regs.get .rsp + 64#64

def wordR (s : Cpu) (i : Nat) := s.mem.readSize .q (sourceR s + BitVec.ofNat 64 (8*i))

private theorem loadR_step (s : Cpu) (i : Nat) (live : s.ms = none) :
    step (readR i) s = {s with regs := s.regs.set .rax (wordR s i), rip := s.rip + 5#64} := by
  unfold readR
  rw [step_mov_reg_mem .q _ _ live rfl]
  simp [wordR, sourceR, Value.writeView_q, Ea.addr, Ea.offset, BitVec.ofNat_add, BitVec.add_assoc]

private theorem storeR_step (s : Cpu) (i : Nat) (live : s.ms = none) :
    step (storeR i) s = {s with
      mem := s.mem.writeSize .q (s.regs.get .rbp + BitVec.ofNat 64 (8*i)) (s.regs.get .rax)
      rip := s.rip + 4#64} := by
  unfold storeR
  rw [step_mov_mem_reg .q _ _ live rfl]
  simp [Ea.addr, Ea.offset, Cpu.getReg]

private def copiedPrefix (s : Cpu) : Nat → Cpu
  | 0 => s
  | n+1 => X86.run (copyWord n) (copiedPrefix s n)

private theorem copyWord_effect (s : Cpu) (i : Nat) (live : s.ms = none) :
    X86.run (copyWord i) s = {s with
      regs := s.regs.set .rax (wordR s i),
      mem := s.mem.writeSize .q (s.regs.get .rbp + BitVec.ofNat 64 (8*i)) (wordR s i),
      rip := s.rip + 9#64} := by
  let mid := step (readR i) s
  have awake : mid.ms = none := (congrArg Cpu.ms (loadR_step s i live)).trans live
  change step (storeR i) mid = _
  rw [storeR_step mid i awake, show mid = _ from loadR_step s i live]
  simp (config := {decide := true}) [Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc]

private theorem copiedPrefix_code (s : Cpu) (n : Nat) :
    copiedPrefix s n = X86.run ((List.range n).flatMap copyWord) s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [copiedPrefix, ih, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    simp only [X86.run, List.foldl_append]

private theorem prefix_effect (s : Cpu) (live : s.ms = none)
    (separate : ∀ i : Fin 4, ∀ j : Fin 8, 32 ≤
      (sourceR s + BitVec.ofNat 64 (8*i.val) + BitVec.ofNat 64 j.val - s.regs.get .rbp).toNat)
    (n : Nat) (bound : n ≤ 4) :
    let out := copiedPrefix s n
    out.ms = none ∧
      out.rip = s.rip + BitVec.ofNat 64 (9*n) ∧
      (∀ r, r ≠ .rax → out.regs.get r = s.regs.get r) ∧
      byteView out.mem = writeWords (byteView s.mem) (s.regs.get .rbp) (wordR s) n := by
  induction n with
  | zero => exact ⟨live, by simp [copiedPrefix], fun _ _ => rfl, rfl⟩
  | succ n ih =>
    let mid := copiedPrefix s n
    obtain ⟨alive, pc, regs, memory⟩ := ih (by omega)
    have dest := regs .rbp (by decide)
    have source : sourceR mid = sourceR s := by rw [sourceR, regs .rsp (by decide)]; rfl
    have value : wordR mid n = wordR s n := by
      unfold wordR
      rw [source, byteView_read64, memory, byteView_read64]
      apply read64_eq_of_cells
      intro j
      exact writeWords_outside _ _ _ n _ ((show 8*n ≤ 32 by omega).trans
        (separate ⟨n, by omega⟩ j))
    simp only [copiedPrefix]
    rw [show X86.run (copyWord n) mid = _ from copyWord_effect mid n alive]
    refine ⟨alive, ?_, ?_, ?_⟩
    · rw [pc, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · intro r different
      rw [Regs.get_set_ne _ _ _ _ different.symm]
      exact regs r different
    · rw [byteView_write64, memory, value, dest]
      rfl

theorem copiedR_effect (s : Cpu) (live : s.ms = none)
    (separate : ∀ i : Fin 4, ∀ j : Fin 8, 32 ≤
      (sourceR s + BitVec.ofNat 64 (8*i.val) + BitVec.ofNat 64 j.val - s.regs.get .rbp).toNat) :
    (copiedR s).ms = none ∧ (copiedR s).rip = s.rip + 41#64 ∧
      (copiedR s).regs.get .rax = 0#64 ∧
      (∀ r, r ≠ .rax → (copiedR s).regs.get r = s.regs.get r) ∧
      byteView (copiedR s).mem = writeWords (byteView s.mem) (s.regs.get .rbp) (wordR s) 4 := by
  obtain ⟨awake, pc, regs, memory⟩ := prefix_effect s live separate 4 (by decide)
  unfold copiedR copyR
  rw [show X86.run ((List.range 4).flatMap copyWord ++ [setStatus]) s =
      step setStatus (copiedPrefix s 4) from by rw [copiedPrefix_code]; exact List.foldl_append ..]
  rw [show step setStatus (copiedPrefix s 4) = _ from step_mov_reg_imm _ _ _ awake]
  simp only [Regs.get_set_same, Value.writeView, Value.trunc, BitVec.zero_and]
  refine ⟨awake, ?_, trivial, ?_, memory⟩
  · rw [pc, BitVec.add_assoc]; rfl
  · intro r different
    rw [Regs.get_set_ne _ _ _ _ different.symm]
    exact regs r different

#print axioms copiedR_effect

open Crypto.X86_64 (Event dataAccesses operandAccess)
open Crypto.SHA512Block.X86_64 (blockObservation)
open Crypto.BlsFpNeg.X86_64 (localAccesses)
open Crypto.Ed25519.PublicKey.X86_64 (fragmentDataGrants_fromObservations)

def copyEvents (pc source destination : Val) : List Event :=
  [(pc, readR 0, [⟨false, source, 8⟩]), (pc + 5#64, storeR 0, [⟨true, destination, 8⟩]),
   (pc + 9#64, readR 1, [⟨false, source + 8#64, 8⟩]), (pc + 14#64, storeR 1, [⟨true, destination + 8#64, 8⟩]),
   (pc + 18#64, readR 2, [⟨false, source + 16#64, 8⟩]), (pc + 23#64, storeR 2, [⟨true, destination + 16#64, 8⟩]),
   (pc + 27#64, readR 3, [⟨false, source + 24#64, 8⟩]), (pc + 32#64, storeR 3, [⟨true, destination + 24#64, 8⟩]),
   (pc + 36#64, setStatus, [])]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem copiedR_observed (s : Cpu) (live : s.ms = none) :
    blockObservation copyR s = copyEvents s.rip (sourceR s) (s.regs.get .rbp) := by
  have concrete : copyR =
      [readR 0, storeR 0, readR 1, storeR 1, readR 2, storeR 2, readR 3, storeR 3, setStatus] := rfl
  rw [concrete]
  simp (config := {decide := true}) [blockObservation, copyEvents, localAccesses,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    dataAccesses, operandAccess, readR, storeR, setStatus, sourceR, step, Cpu.stopped, live,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem,
    Cpu.setRip, Cpu.setReg, Cpu.getReg, Ea.addr, Ea.offset, Value.writeView, Value.trunc_q,
    Regs.get_set_ne, BitVec.add_assoc]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7000000 in
theorem copyR_replay {scope : BorrowScope} {base : Val} {s : Cpu} {authority : Authority}
    (pc : s.rip = base + 309#64) (live : s.ms = none) (text : loaded image base s)
    (code : CodeAuthority image base authority) (rights : ScopedAuthority scope authority)
    (owned : ∀ j < byteLength image, scope.protected (base + BitVec.ofNat 64 j))
    (readable : ∀ j < 32, canonical (sourceR s + BitVec.ofNat 64 j) = true ∧
      authority.readable (sourceR s + BitVec.ofNat 64 j))
    (writable : ∀ j < 32, canonical (s.regs.get .rbp + BitVec.ofNat 64 j) = true ∧
      authority.writable (s.regs.get .rbp + BitVec.ofNat 64 j))
    (separate : ∀ i : Fin 4, ∀ j : Fin 8, 32 ≤
      (sourceR s + BitVec.ofNat 64 (8*i.val) + BitVec.ofNat 64 j.val - s.regs.get .rbp).toNat) :
    Replay scope s (copyEvents s.rip (sourceR s) (s.regs.get .rbp)) (copiedR s) := by
  have grants : observedDataGrants authority copyR s := by
    apply fragmentDataGrants_fromObservations
    · intro i h u
      have concrete : copyR =
          [readR 0, storeR 0, readR 1, storeR 1, readR 2, storeR 2, readR 3, storeR 3, setStatus] := rfl
      rw [concrete] at h
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · intro e inTrace a seen p member
      have touches : a ∈ (blockObservation copyR s).flatMap (fun ev => ev.2.2) :=
        List.mem_flatMap.mpr ⟨e, inTrace, seen⟩
      rw [copiedR_observed s live] at touches
      simp only [copyEvents, List.flatMap_cons, List.flatMap_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at touches
      obtain ⟨j, hj, rfl⟩ := member
      rcases touches with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals change j < 8 at hj
      all_goals simp only [Bool.false_eq_true, if_false, if_true, BitVec.add_assoc]
      · exact readable j (by omega)
      · exact writable j (by omega)
      · simpa only [BitVec.ofNat_add] using readable (8+j) (by omega)
      · simpa only [BitVec.ofNat_add] using writable (8+j) (by omega)
      · simpa only [BitVec.ofNat_add] using readable (16+j) (by omega)
      · simpa only [BitVec.ofNat_add] using writable (16+j) (by omega)
      · simpa only [BitVec.ofNat_add] using readable (24+j) (by omega)
      · simpa only [BitVec.ofNat_add] using writable (24+j) (by omega)
  have placed := fragmentPlacement_fromText (decoder := seedDecode) (code := copyR) (off := 309)
    (by decide +kernel) pc text code grants (copiedR_effect s live separate).1
  obtain ⟨events, run⟩ := placed.replay
  rw [← copiedR_observed s live, ← seed_events run]
  exact Replay.ofSeed run rights owned

#print axioms copyR_replay

end Crypto.Ed25519.Sign.X86_64
