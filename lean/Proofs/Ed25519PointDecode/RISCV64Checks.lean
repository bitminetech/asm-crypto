import Proofs.Ed25519PointDecode.RISCV64Segments

namespace Crypto.Ed25519.PointDecode.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Instruction Branch Width)
open Crypto.Poly1305.RISCV64 (Op scalar execute decodeChunk dataEvents)
open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64.SailPort (RAMWindow ChunkPacked)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText BorrowedSailTrace observePolyCode)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)

def loadLimb (dst : Reg) (offset : Nat) : Op :=
  scalar (.load .double dst 2 (BitVec.ofNat 64 offset)) 2

def localWord (s : CPU) (offset : Nat) : Addr :=
  s.mem.read64 (s.reg 2#5 + BitVec.ofNat 64 offset)

def moreXor (lhs rhs : Nat) : List Op :=
  [loadLimb 6 lhs, loadLimb 7 rhs, scalar (.xor 6 6 7) 4, scalar (.or 5 5 6) 4]

def compareWords (lhs rhs : Nat) : List Op :=
  [loadLimb 5 lhs, loadLimb 7 rhs, scalar (.xor 5 5 7) 4] ++
    moreXor (lhs + 8) (rhs + 8) ++ moreXor (lhs + 16) (rhs + 16) ++ moreXor (lhs + 24) (rhs + 24)

def sameWords (s : CPU) (lhs rhs : Nat) : Prop :=
  localWord s lhs = localWord s rhs ∧
  localWord s (lhs + 8) = localWord s (rhs + 8) ∧
  localWord s (lhs + 16) = localWord s (rhs + 16) ∧
  localWord s (lhs + 24) = localWord s (rhs + 24)

instance (s : CPU) (lhs rhs : Nat) : Decidable (sameWords s lhs rhs) := by
  unfold sameWords
  infer_instance

def selectRoot (slot : Addr) : List Op := [scalar (.addi 18 2 slot) 4]

theorem selectRoot_decoded :
    (image 113 1).mapM decodeChunk = some (selectRoot 32) ∧
    (image 151 1).mapM decodeChunk = some (selectRoot 160) := by
  decide +kernel

theorem selectRoot_effect (s : CPU) (slot : Addr) :
    let t := execute (selectRoot slot) s
    t.pc = s.pc + 4#64 ∧ t.mem = s.mem ∧ t.reg 2#5 = s.reg 2#5 ∧
    t.reg 8#5 = s.reg 8#5 ∧ t.reg 9#5 = s.reg 9#5 ∧ t.reg 18#5 = s.reg 2#5 + slot := by
  simp (config := {decide := true}) [selectRoot, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, CPU.advance, CPU.put, CPU.reg]

def firstCheck : List Op := compareWords 224 128 ++ [scalar (.branch .eq 5 0 72#64) 4]
def secondCheck : List Op := compareWords 224 192 ++ [scalar (.branch .ne 5 0 168#64) 4]

theorem rootChecks_decoded :
    (image 114 16).mapM decodeChunk = some firstCheck ∧
    (image 130 16).mapM decodeChunk = some secondCheck := by
  decide +kernel

theorem compareWords_effect (s : CPU) (lhs rhs : Nat) :
    let t := execute (compareWords lhs rhs) s
    t.pc = s.pc + 44#64 ∧ t.mem = s.mem ∧ t.reg 2#5 = s.reg 2#5 ∧
    (t.reg 5#5 = 0#64 ↔ sameWords s lhs rhs) := by
  simp (config := {decide := true}) [compareWords, moreXor, loadLimb, sameWords, localWord,
    execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, Width.load, CPU.advance, CPU.put, CPU.reg, BitVec.add_assoc,
    BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, and_assoc]

theorem compareWords_preserves (s : CPU) (lhs rhs : Nat) (r : Reg)
    (nonzero : r ≠ 0#5) (not5 : r ≠ 5#5) (not6 : r ≠ 6#5) (not7 : r ≠ 7#5) :
    (execute (compareWords lhs rhs) s).reg r = s.reg r := by
  simp [compareWords, moreXor, loadLimb, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_put, nonzero, not5, not6, not7]

private theorem branchOnWord (s : CPU) (d : Addr) (cond : Bool) :
    let op := scalar (.branch (if cond then .eq else .ne) 5 0 d) 4
    let t := op.step s
    (t.pc = s.pc + (if (s.reg 5#5 == 0#64) == cond then d else 4#64)) ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  cases cond <;>
    simp [scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Instruction.step, Branch.taken, zero, CPU.advance]
  all_goals split <;> simp_all

attribute [local irreducible] compareWords

set_option maxHeartbeats 1800000 in
theorem firstCheck_effect (s : CPU) :
    let t := execute firstCheck s
    t.pc = s.pc + (if sameWords s 224 128 then 116#64 else 48#64) ∧
    t.mem = s.mem ∧ t.reg 2#5 = s.reg 2#5 := by
  let mid := execute (compareWords 224 128) s
  obtain ⟨ready, mem, sp, eq⟩ := compareWords_effect s 224 128
  obtain ⟨edge, branchMem, branchRegs⟩ := branchOnWord mid 72#64 true
  rw [firstCheck, Crypto.Poly1305.RISCV64.execute_append]
  refine ⟨?_, branchMem.trans mem, ?_⟩
  · change ((scalar (.branch .eq 5 0 72#64) 4).step mid).pc = _
    change ((scalar (.branch .eq 5 0 72#64) 4).step mid).pc =
      mid.pc + (if (mid.reg 5#5 == 0#64) == true then 72#64 else 4#64) at edge
    change mid.pc = s.pc + 44#64 at ready
    rw [edge, ready]
    by_cases h : sameWords s 224 128
    · have zero : (mid.reg 5#5 == 0#64) = true := beq_iff_eq.mpr (eq.mpr h)
      simp [h, zero, BitVec.add_assoc]
    · have nonzero : (mid.reg 5#5 == 0#64) = false :=
        Bool.eq_false_of_not_eq_true (fun yes => h (eq.mp (beq_iff_eq.mp yes)))
      simp [h, nonzero, BitVec.add_assoc]
  · change ((scalar (.branch .eq 5 0 72#64) 4).step mid).reg 2#5 = _
    change ((scalar (.branch .eq 5 0 72#64) 4).step mid).regs = mid.regs at branchRegs
    exact (by simp only [CPU.reg, branchRegs]; exact sp)

set_option maxHeartbeats 1800000 in
theorem secondCheck_effect (s : CPU) :
    let t := execute secondCheck s
    t.pc = s.pc + (if sameWords s 224 192 then 48#64 else 212#64) ∧
    t.mem = s.mem ∧ t.reg 2#5 = s.reg 2#5 := by
  let mid := execute (compareWords 224 192) s
  obtain ⟨ready, mem, sp, eq⟩ := compareWords_effect s 224 192
  obtain ⟨edge, branchMem, branchRegs⟩ := branchOnWord mid 168#64 false
  rw [secondCheck, Crypto.Poly1305.RISCV64.execute_append]
  refine ⟨?_, branchMem.trans mem, ?_⟩
  · change ((scalar (.branch .ne 5 0 168#64) 4).step mid).pc = _
    change ((scalar (.branch .ne 5 0 168#64) 4).step mid).pc =
      mid.pc + (if (mid.reg 5#5 == 0#64) == false then 168#64 else 4#64) at edge
    change mid.pc = s.pc + 44#64 at ready
    rw [edge, ready]
    by_cases h : sameWords s 224 192
    · have zero : (mid.reg 5#5 == 0#64) = true := beq_iff_eq.mpr (eq.mpr h)
      simp [h, zero, BitVec.add_assoc]
    · have nonzero : (mid.reg 5#5 == 0#64) = false :=
        Bool.eq_false_of_not_eq_true (fun yes => h (eq.mp (beq_iff_eq.mp yes)))
      simp [h, nonzero, BitVec.add_assoc]
  · change ((scalar (.branch .ne 5 0 168#64) 4).step mid).reg 2#5 = _
    change ((scalar (.branch .ne 5 0 168#64) 4).step mid).regs = mid.regs at branchRegs
    exact (by simp only [CPU.reg, branchRegs]; exact sp)

theorem rootChecks_preserve (s : CPU) (r : Reg)
    (nonzero : r ≠ 0#5) (not5 : r ≠ 5#5) (not6 : r ≠ 6#5) (not7 : r ≠ 7#5) :
    (execute firstCheck s).reg r = s.reg r ∧ (execute secondCheck s).reg r = s.reg r := by
  have hold (lhs rhs : Nat) (d : Addr) (cond : Bool) :
      let before := execute (compareWords lhs rhs) s
      ((scalar (.branch (if cond then .eq else .ne) 5 0 d) 4).step before).reg r = s.reg r := by
    dsimp only
    rw [CPU.reg, (branchOnWord (execute (compareWords lhs rhs) s) d cond).2.2]
    exact compareWords_preserves s lhs rhs r nonzero not5 not6 not7
  constructor
  · rw [firstCheck, Crypto.Poly1305.RISCV64.execute_append]
    exact hold 224 128 72 true
  · rw [secondCheck, Crypto.Poly1305.RISCV64.execute_append]
    exact hold 224 192 168 false

def nonzeroWords : List Op := [loadLimb 5 96] ++
  [loadLimb 6 104, scalar (.or 5 5 6) 4, loadLimb 6 112, scalar (.or 5 5 6) 4,
    loadLimb 6 120, scalar (.or 5 5 6) 4]

def zeroWords (s : CPU) : Prop :=
  localWord s 96 = 0#64 ∧ localWord s 104 = 0#64 ∧ localWord s 112 = 0#64 ∧ localWord s 120 = 0#64

instance (s : CPU) : Decidable (zeroWords s) := by unfold zeroWords; infer_instance

def checkNonzero : List Op := nonzeroWords ++ [scalar (.branch .ne 5 0 6#64) 4]
def checkNegativeZero : List Op := [scalar (.branch .ne 9 0 112#64) 2]
def checkParity : List Op := [loadLimb 5 96, scalar (.andi 5 5 1#64) 4, scalar (.branch .eq 5 9 22#64) 4]

theorem signChecks_decoded :
    (image 155 8).mapM decodeChunk = some checkNonzero ∧
    (image 163 1).mapM decodeChunk = some checkNegativeZero ∧
    (image 164 3).mapM decodeChunk = some checkParity := by
  decide +kernel

private theorem nonzeroWords_effect (s : CPU) :
    let t := execute nonzeroWords s
    t.pc = s.pc + 20#64 ∧ t.mem = s.mem ∧ t.reg 2#5 = s.reg 2#5 ∧
    t.reg 9#5 = s.reg 9#5 ∧ (t.reg 5#5 = 0#64 ↔ zeroWords s) := by
  simp (config := {decide := true}) [nonzeroWords, loadLimb, zeroWords, localWord,
    execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, Width.load, CPU.advance, CPU.put, CPU.reg, BitVec.add_assoc,
    BitVec.or_eq_zero_iff, and_assoc]

attribute [local irreducible] nonzeroWords

set_option maxHeartbeats 1800000 in
theorem checkNonzero_effect (s : CPU) :
    let t := execute checkNonzero s
    t.pc = s.pc + (if zeroWords s then 24#64 else 26#64) ∧
    t.mem = s.mem ∧ t.reg 2#5 = s.reg 2#5 ∧ t.reg 9#5 = s.reg 9#5 := by
  let mid := execute nonzeroWords s
  obtain ⟨ready, mem, sp, sign, eq⟩ := nonzeroWords_effect s
  obtain ⟨edge, branchMem, branchRegs⟩ := branchOnWord mid 6#64 false
  rw [checkNonzero, Crypto.Poly1305.RISCV64.execute_append]
  refine ⟨?_, branchMem.trans mem, ?_, ?_⟩
  · change ((scalar (.branch .ne 5 0 6#64) 4).step mid).pc = _
    change ((scalar (.branch .ne 5 0 6#64) 4).step mid).pc =
      mid.pc + (if (mid.reg 5#5 == 0#64) == false then 6#64 else 4#64) at edge
    change mid.pc = s.pc + 20#64 at ready
    rw [edge, ready]
    by_cases h : zeroWords s
    · have zero : (mid.reg 5#5 == 0#64) = true := beq_iff_eq.mpr (eq.mpr h)
      simp [h, zero, BitVec.add_assoc]
    · have nonzero : (mid.reg 5#5 == 0#64) = false :=
        Bool.eq_false_of_not_eq_true (fun yes => h (eq.mp (beq_iff_eq.mp yes)))
      simp [h, nonzero, BitVec.add_assoc]
  · change ((scalar (.branch .ne 5 0 6#64) 4).step mid).reg 2#5 = _
    change ((scalar (.branch .ne 5 0 6#64) 4).step mid).regs = mid.regs at branchRegs
    exact (by simp only [CPU.reg, branchRegs]; exact sp)
  · change ((scalar (.branch .ne 5 0 6#64) 4).step mid).reg 9#5 = _
    change ((scalar (.branch .ne 5 0 6#64) 4).step mid).regs = mid.regs at branchRegs
    exact (by simp only [CPU.reg, branchRegs]; exact sign)

theorem checkNegativeZero_effect (s : CPU) :
    let t := execute checkNegativeZero s
    t.pc = s.pc + (if s.reg 9#5 = 0#64 then 2#64 else 112#64) ∧
    t.mem = s.mem ∧ t.regs = s.regs := by
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  simp [checkNegativeZero, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Branch.taken, zero, CPU.advance]
  split <;> exact ⟨rfl, rfl, rfl⟩

theorem checkParity_effect (s : CPU) :
    let t := execute checkParity s
    t.pc = s.pc + (if (localWord s 96).toNat % 2 = (s.reg 9#5).toNat then 28#64 else 10#64) ∧
    t.mem = s.mem ∧ t.reg 2#5 = s.reg 2#5 := by
  have bit (x y : Addr) : x &&& 1#64 = y ↔ x.toNat % 2 = y.toNat := by
    rw [← BitVec.toNat_inj, BitVec.toNat_and]
    change (x.toNat &&& (2 ^ 1 - 1) = y.toNat) ↔ _
    rw [Nat.and_two_pow_sub_one_eq_mod]
  simp (config := {decide := true}) [checkParity, localWord, loadLimb, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    Width.load, Branch.taken, CPU.advance, CPU.put, CPU.reg, BitVec.add_assoc, bit]
  split <;> simp_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem firstCheckSail {scope : BorrowScope} {base : Addr} {s : CPU}
    (text : CallerText linkedText base 590 s) (pc : s.pc = base + 296#64)
    (even : s.pc.toNat % 2 = 0)
    (permissions : ScopedPermissions scope s.mem)
    (data : ∀ a ∈ dataEvents firstCheck s,
      a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2) :
    BorrowedSailTrace scope.protected s (observePolyCode firstCheck s)
      (execute firstCheck s) := by
  apply segment (start := 114) (count := 16) _ text pc even
  · decide +kernel
  · unfold ChunkPacked; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact permissions
  · exact data

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem secondCheckSail {scope : BorrowScope} {base : Addr} {s : CPU}
    (text : CallerText linkedText base 590 s) (pc : s.pc = base + 344#64)
    (even : s.pc.toNat % 2 = 0)
    (permissions : ScopedPermissions scope s.mem)
    (data : ∀ a ∈ dataEvents secondCheck s,
      a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2) :
    BorrowedSailTrace scope.protected s (observePolyCode secondCheck s)
      (execute secondCheck s) := by
  apply segment (start := 130) (count := 16) _ text pc even
  · decide +kernel
  · unfold ChunkPacked; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact permissions
  · exact data

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem checkNonzeroSail {scope : BorrowScope} {base : Addr} {s : CPU}
    (text : CallerText linkedText base 590 s) (pc : s.pc = base + 420#64)
    (even : s.pc.toNat % 2 = 0)
    (permissions : ScopedPermissions scope s.mem)
    (data : ∀ a ∈ dataEvents checkNonzero s,
      a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2) :
    BorrowedSailTrace scope.protected s (observePolyCode checkNonzero s)
      (execute checkNonzero s) := by
  apply segment (start := 155) (count := 8) _ text pc even
  · decide +kernel
  · unfold ChunkPacked; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact permissions
  · exact data

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem checkNegativeZeroSail {scope : BorrowScope} {base : Addr} {s : CPU}
    (text : CallerText linkedText base 590 s) (pc : s.pc = base + 444#64)
    (even : s.pc.toNat % 2 = 0)
    (permissions : ScopedPermissions scope s.mem) :
    BorrowedSailTrace scope.protected s (observePolyCode checkNegativeZero s)
      (execute checkNegativeZero s) := by
  apply segment (start := 163) (count := 1) _ text pc even
  · decide +kernel
  · unfold ChunkPacked; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact permissions
  · intro a member
    have empty : dataEvents checkNegativeZero s = [] := rfl
    rw [empty] at member
    exact False.elim (List.not_mem_nil member)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem checkParitySail {scope : BorrowScope} {base : Addr} {s : CPU}
    (text : CallerText linkedText base 590 s) (pc : s.pc = base + 446#64)
    (even : s.pc.toNat % 2 = 0)
    (permissions : ScopedPermissions scope s.mem)
    (data : ∀ a ∈ dataEvents checkParity s,
      a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2) :
    BorrowedSailTrace scope.protected s (observePolyCode checkParity s)
      (execute checkParity s) := by
  apply segment (start := 164) (count := 3) _ text pc even
  · decide +kernel
  · unfold ChunkPacked; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact permissions
  · exact data

def selectionStart (corrected : Bool) : Nat := if corrected then 151 else 113
def selectionPC (corrected : Bool) : Addr := if corrected then 408 else 292
def selectionSlot (corrected : Bool) : Addr := if corrected then 160 else 32

set_option maxRecDepth 16000 in
theorem selectRootSail {scope : BorrowScope} {base : Addr} {s : CPU} (corrected : Bool)
    (text : CallerText linkedText base 590 s) (pc : s.pc = base + selectionPC corrected)
    (even : s.pc.toNat % 2 = 0) (permissions : ScopedPermissions scope s.mem) :
    let code := selectRoot (selectionSlot corrected)
    BorrowedSailTrace scope.protected s (observePolyCode code s) (execute code s) := by
  apply segment (start := selectionStart corrected) (count := 1) _ text
  · cases corrected <;> exact pc
  · exact even
  · cases corrected <;> decide +kernel
  · unfold ChunkPacked
    cases corrected <;> decide +kernel
  · cases corrected <;> decide +kernel
  · cases corrected <;> decide +kernel
  · cases corrected <;> decide +kernel
  · exact permissions
  · intro a member
    have empty : dataEvents (selectRoot (selectionSlot corrected)) s = [] := by cases corrected <;> rfl
    rw [empty] at member
    exact False.elim (List.not_mem_nil member)

end Crypto.Ed25519.PointDecode.RISCV64
