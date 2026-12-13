import Proofs.BlsFp2MulStandard.X86Leaf

namespace Crypto.BlsFp2MulStandard.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Event byteView byteView_read64 DataByte)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpMul (referenceValue)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.BlsFp2Mul (FieldWrite fieldRegion read_field_agree)
open Crypto.BlsFp2Mul.X86_64 (CapturedRegisters)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

attribute [local irreducible] actualEntry
set_option maxRecDepth 22000
set_option maxHeartbeats 5000000

private theorem saved_base {sha : Bool} {start curr : Cpu} (site : Site)
    (ready : CallReady sha site start curr) (ptrs : Pointers start curr) :
    Crypto.BlsFpMul.X86_64.StandardCall.savedBase (actualEntry sha site start curr) = (childSpill start).base := by
  change Crypto.BlsFpMul.X86_64.savedBase (actualEntry sha site start curr) = (childSpill start).base
  exact child_base site ready ptrs

theorem saved_frame {sha : Bool} {base : Val} (c : Invocation sha base) {curr : Cpu} (site : Site)
    (ready : CallReady sha site c.cpu curr) (ptrs : Pointers c.cpu curr) (q : Val)
    (outside : ¬ (childSpill c.cpu).Contains q) :
    (backingMemory sha .multiply (actualEntry sha site c.cpu curr)).cells q =
      (byteView (actualEntry sha site c.cpu curr).mem).cells q := by
  have far : 64 ≤ (q - (childSpill c.cpu).base).toNat := caller_outside_delta _ (child_valid c) q outside
  rw [← saved_base site ready ptrs] at far
  cases sha
  · exact Crypto.BlsFpMul.X86_64.StandardCall.pushed_byte _ q (Nat.le_trans (by decide : 56 ≤ 64) far)
  · exact Crypto.BlsFpMul.X86_64.ADX.pushed_byte _ q (Nat.le_trans (by decide : 56 ≤ 64) far)

private theorem saved_read64 {sha : Bool} {base : Val} (c : Invocation sha base) {curr : Cpu} (site : Site)
    (ready : CallReady sha site c.cpu curr) (ptrs : Pointers c.cpu curr)
    (r : Region) (valid : r.Valid) (away : (childSpill c.cpu).Disjoint r) (off : Nat) (fit : off+8 ≤ r.bytes) :
    (backingMemory sha .multiply (actualEntry sha site c.cpu curr)).read64 (r.base + BitVec.ofNat 64 off) =
      (byteView (actualEntry sha site c.cpu curr).mem).read64 (r.base + BitVec.ofNat 64 off) := by
  apply read64_eq_of_cells _
  intro i
  apply saved_frame c site ready ptrs
  intro touched
  apply away _ ⟨touched, ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ valid _ (by have := i.isLt; omega)

private theorem saved_operand {sha : Bool} {base : Val} (c : Invocation sha base) {curr : Cpu} (site : Site)
    (ready : CallReady sha site c.cpu curr) (ptrs : Pointers c.cpu curr)
    (r : Region) (size : r.bytes = 48) (valid : r.Valid) (apart : (childSpill c.cpu).Disjoint r) :
    Crypto.BlsFpNeg.ARM64.readWords (backingMemory sha .multiply (actualEntry sha site c.cpu curr)) r.base =
      Crypto.BlsFpNeg.ARM64.readWords (byteView (actualEntry sha site c.cpu curr).mem) r.base := by
  apply read_field_agree _
  · cases r; cases size; exact valid
  · intro p hit
    apply saved_frame c site ready ptrs
    intro write
    apply apart p ⟨write, ?_⟩
    cases r; cases size; exact hit

section baseline
open Crypto.BlsFpMul.X86_64.StandardCall

theorem run_baseline {base : Val} (c : Invocation false base) {curr : Cpu} (site : Site)
    (op : site.op = .multiply) (ptrs : Pointers c.cpu curr) (ready : CallReady false site c.cpu curr)
    (placed : Placed false c.cpu (actualEntry false site c.cpu curr) c.authority)
    (pool : PoolReady false c.cpu (actualEntry false site c.cpu curr))
    (right : (memoryWords (actualEntry false site c.cpu curr) (srcB (actualEntry false site c.cpu curr))).value < modulus) :
    let entry := actualEntry false site c.cpu curr
    let out := execute stagedCode entry
    ∃ events, Path false c.cpu c.authority entry events out ∧
      Nonempty (ScalarResult false .multiply entry out) ∧ CapturedRegisters entry out ∧
      LeafObservation false .multiply c.cpu c.authority entry events := by
  let entry := actualEntry false site c.cpu curr
  let callee := imageAddress false c.cpu.rip .mul
  have pc : entry.rip = callee := by
    have h := ready.callee
    rw [op] at h
    exact h
  have a := ready.left.trans (ptrs.resolve site.arguments.left)
  have b := ready.right.trans (ptrs.resolve site.arguments.right)
  have dst := ready.destination.trans (ptrs.resolve site.arguments.result)
  have saved : savedBase entry = (childSpill c.cpu).base := saved_base site ready ptrs
  have valid : (Crypto.BlsFp2Mul.fieldRegion (entry.regs.get .rdx)).Valid := by rw [dst]; exact result_field c site
  have poolBase : modulusAddress callee = (poolRegion false c.cpu .multiply).base := rfl
  have readPool : (childSpill c.cpu).Disjoint (poolRegion false c.cpu .multiply) :=
    fun p h => c.stackPool .multiply p ⟨child_contained c p h.1, h.2⟩
  have poolField : (Crypto.BlsFp2Mul.fieldRegion (poolRegion false c.cpu .multiply).base).Valid := by
    have h := c.poolValid .multiply
    change (poolRegion false c.cpu .multiply).base.toNat + 56 ≤ 2^64 at h
    change (poolRegion false c.cpu .multiply).base.toNat + 48 ≤ 2^64
    omega
  have tableApart : (childSpill c.cpu).Disjoint (Crypto.BlsFp2Mul.fieldRegion (poolRegion false c.cpu .multiply).base) := by
    intro p ⟨hit, inField⟩
    apply readPool p ⟨hit, ?_⟩
    exact ⟨inField.1, Nat.lt_of_lt_of_le inField.2 (Nat.add_le_add_left (by decide : 48 ≤ 56) _)⟩
  have tableWords := saved_operand c site ready ptrs _ rfl poolField tableApart
  have inverseWord := saved_read64 c site ready ptrs _ (c.poolValid .multiply) readPool 48 (by change 48 + 8 ≤ 56; decide)
  have operandA := saved_operand c site ready ptrs _ rfl (operand_fields c site).1 (child_apart_operands c site).1
  have operandB := saved_operand c site ready ptrs _ rfl (operand_fields c site).2 (child_apart_operands c site).2
  have savedWordsA : memoryWords (afterSave entry) (entry.regs.get .rdi) = memoryWords entry (entry.regs.get .rdi) := by
    rw [a, words_view, words_view]
    exact operandA
  have savedWordsB : memoryWords (afterSave entry) (entry.regs.get .rsi) = memoryWords entry (entry.regs.get .rsi) := by
    rw [b, words_view, words_view]
    exact operandB
  have inputs : Inputs entry callee := by
    refine ⟨ready.live, pc, ?_, ?_, ?_⟩
    · change memoryWords (afterSave entry) (modulusAddress callee) = _
      rw [poolBase, words_view]
      exact tableWords.trans ((words_view _ _).symm.trans (pool.words .multiply))
    · change (afterSave entry).mem.readSize .q (callee + BitVec.ofNat 64 (Crypto.BlsFpMul.Standard.x86ModulusOffset + 48)) = _
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, show callee + BitVec.ofNat 64 Crypto.BlsFpMul.Standard.x86ModulusOffset =
        (poolRegion false c.cpu .multiply).base from poolBase, byteView_read64]
      exact inverseWord.trans ((byteView_read64 _ _).symm.trans pool.inverse)
    · rw [pack_words]
      change (memoryWords (afterSave entry) (entry.regs.get .rsi)).value < _
      rw [savedWordsB]
      exact right
  have win := leaf_windows c site ptrs ready
  have grants : CallGrants c.authority callee entry := by
    constructor
    · intro off width fit p hit
      obtain ⟨j, hi, eq⟩ := hit
      subst p
      dsimp only at hi ⊢
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact win.left _ (by omega)
    · intro off width fit p hit
      obtain ⟨j, hi, eq⟩ := hit
      subst p
      dsimp only at hi ⊢
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact win.right _ (by omega)
    · intro off width fit p hit
      obtain ⟨j, hi, eq⟩ := hit
      subst p
      dsimp only at hi ⊢
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact win.writes _ (by omega)
    · intro off fit p hit
      obtain ⟨j, hi, eq⟩ := hit
      subst p
      dsimp only at hi ⊢
      rw [saved, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact c.readStack _ (child_contained c _ (caller_region_contains_offset _ (child_valid c) _ (by change _ < 64; omega)))
    · intro off fit p hit
      obtain ⟨j, hi, eq⟩ := hit
      subst p
      dsimp only at hi ⊢
      rw [saved, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact c.writeStack _ (child_contained c _ (caller_region_contains_offset _ (child_valid c) _ (by change _ < 64; omega)))
    · intro p hit
      obtain ⟨j, hi, eq⟩ := hit
      subst p
      dsimp only at hi ⊢
      exact win.link _ hi
    · intro off width low fit p hit
      obtain ⟨j, hi, eq⟩ := hit
      subst p
      dsimp only at hi ⊢
      let off0 := Crypto.BlsFpMul.Standard.x86ModulusOffset
      have eq : callee + BitVec.ofNat 64 off + BitVec.ofNat 64 j =
          (poolRegion false c.cpu .multiply).base + BitVec.ofNat 64 (off+j-off0) := by
        rw [← poolBase]
        change callee + BitVec.ofNat 64 off + BitVec.ofNat 64 j =
          (callee + BitVec.ofNat 64 off0) + BitVec.ofNat 64 (off+j-off0)
        rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
        congr 2
        dsimp [off0]
        omega
      rw [eq]
      exact pool_byte_access c .multiply _ (by change _ < 56; dsimp [off0]; omega)
  have shape : Crypto.BlsFpMul.X86_64.StandardCall.stackRegion entry = childSpill c.cpu := by
    unfold Crypto.BlsFpMul.X86_64.StandardCall.stackRegion
    rw [saved]
    rfl
  have numeric := native_result entry callee inputs (shape.symm ▸ child_valid c) valid
    (by rw [shape]; change (childSpill c.cpu).Disjoint (Crypto.BlsFp2Mul.fieldRegion (entry.regs.get .rdx)); rw [dst]; exact child_apart_destination c site)
    win.returnOK
  obtain ⟨events, path⟩ := fragment_replay (ops := stagedCode) image_checked (by simpa using pc)
    (placed.image .mul) (placed.code .mul) (call_grants inputs grants) numeric.live
  have effect : FieldWrite (backingMemory false .multiply entry) (byteView (execute stagedCode entry).mem)
      (entry.regs.get .rdx) (accumWords (reducedState entry)) := by
    rw [numeric.memory]
    exact FieldWrite.of_store _ _ _ valid
  have value := numeric.value
  rw [pack_words, pack_words] at value
  change _ = referenceValue (memoryWords (afterSave entry) (entry.regs.get .rdi)).value
    (memoryWords (afterSave entry) (entry.regs.get .rsi)).value at value
  rw [savedWordsA, savedWordsB] at value
  exact ⟨events, mul_family path,
    ⟨⟨_, effect, value, numeric.status, numeric.stack, numeric.returns, numeric.live⟩⟩,
    ⟨numeric.rbx, numeric.rbp, numeric.r12⟩, inputs, path.observes⟩

end baseline

section adx
open Crypto.BlsFpMul.X86_64.ADX

theorem run_adx {base : Val} (c : Invocation true base) {curr : Cpu} (site : Site)
    (op : site.op = .multiply) (ptrs : Pointers c.cpu curr) (ready : CallReady true site c.cpu curr)
    (placed : Placed true c.cpu (actualEntry true site c.cpu curr) c.authority)
    (pool : PoolReady true c.cpu (actualEntry true site c.cpu curr))
    (right : (memoryWords (actualEntry true site c.cpu curr) (srcB (actualEntry true site c.cpu curr))).value < modulus) :
    let entry := actualEntry true site c.cpu curr
    let out := execute stagedCode entry
    ∃ events, Path true c.cpu c.authority entry events out ∧
      Nonempty (ScalarResult true .multiply entry out) ∧ CapturedRegisters entry out ∧
      LeafObservation true .multiply c.cpu c.authority entry events := by
  let entry := actualEntry true site c.cpu curr
  let callee := imageAddress true c.cpu.rip .adx
  have pc : entry.rip = callee := by
    have h := ready.callee
    rw [op] at h
    exact h
  have a := ready.left.trans (ptrs.resolve site.arguments.left)
  have b := ready.right.trans (ptrs.resolve site.arguments.right)
  have dst := ready.destination.trans (ptrs.resolve site.arguments.result)
  have saved : savedBase entry = (childSpill c.cpu).base := saved_base site ready ptrs
  have valid : (Crypto.BlsFp2Mul.fieldRegion (entry.regs.get .rdx)).Valid := by rw [dst]; exact result_field c site
  have poolBase : modulusAddress callee = (poolRegion true c.cpu .multiply).base := rfl
  have readPool : (childSpill c.cpu).Disjoint (poolRegion true c.cpu .multiply) :=
    fun p h => c.stackPool .multiply p ⟨child_contained c p h.1, h.2⟩
  have poolField : (Crypto.BlsFp2Mul.fieldRegion (poolRegion true c.cpu .multiply).base).Valid := by
    have h := c.poolValid .multiply
    change (poolRegion true c.cpu .multiply).base.toNat + 56 ≤ 2^64 at h
    change (poolRegion true c.cpu .multiply).base.toNat + 48 ≤ 2^64
    omega
  have tableApart : (childSpill c.cpu).Disjoint (Crypto.BlsFp2Mul.fieldRegion (poolRegion true c.cpu .multiply).base) := by
    intro p ⟨hit, inField⟩
    apply readPool p ⟨hit, ?_⟩
    exact ⟨inField.1, Nat.lt_of_lt_of_le inField.2 (Nat.add_le_add_left (by decide : 48 ≤ 56) _)⟩
  have tableWords := saved_operand c site ready ptrs _ rfl poolField tableApart
  have inverseWord := saved_read64 c site ready ptrs _ (c.poolValid .multiply) readPool 48 (by change 48 + 8 ≤ 56; decide)
  have operandA := saved_operand c site ready ptrs _ rfl (operand_fields c site).1 (child_apart_operands c site).1
  have operandB := saved_operand c site ready ptrs _ rfl (operand_fields c site).2 (child_apart_operands c site).2
  have savedWordsA : memoryWords (afterSave entry) (entry.regs.get .rdi) = memoryWords entry (entry.regs.get .rdi) := by
    rw [a, words_view, words_view]
    exact operandA
  have savedWordsB : memoryWords (afterSave entry) (entry.regs.get .rsi) = memoryWords entry (entry.regs.get .rsi) := by
    rw [b, words_view, words_view]
    exact operandB
  have inputs : Inputs entry callee := by
    refine ⟨ready.live, pc, ?_, ?_, ?_⟩
    · change memoryWords (afterSave entry) (modulusAddress callee) = _
      rw [poolBase, words_view]
      exact tableWords.trans ((words_view _ _).symm.trans (pool.words .multiply))
    · change (afterSave entry).mem.readSize .q (callee + BitVec.ofNat 64 (Crypto.BlsFpMul.Standard.x86ADXModulusOffset + 48)) = _
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, show callee + BitVec.ofNat 64 Crypto.BlsFpMul.Standard.x86ADXModulusOffset =
        (poolRegion true c.cpu .multiply).base from poolBase, byteView_read64]
      exact inverseWord.trans ((byteView_read64 _ _).symm.trans pool.inverse)
    · rw [pack_words]
      change (memoryWords (afterSave entry) (entry.regs.get .rsi)).value < _
      rw [savedWordsB]
      exact right
  have win := leaf_windows c site ptrs ready
  have grants : CallGrants c.authority callee entry := by
    constructor
    · intro off width fit p hit
      obtain ⟨j, hi, eq⟩ := hit
      subst p
      dsimp only at hi ⊢
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact win.left _ (by omega)
    · intro off width fit p hit
      obtain ⟨j, hi, eq⟩ := hit
      subst p
      dsimp only at hi ⊢
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact win.right _ (by omega)
    · intro off width fit p hit
      obtain ⟨j, hi, eq⟩ := hit
      subst p
      dsimp only at hi ⊢
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact win.writes _ (by omega)
    · intro off fit p hit
      obtain ⟨j, hi, eq⟩ := hit
      subst p
      dsimp only at hi ⊢
      rw [saved, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact c.readStack _ (child_contained c _ (caller_region_contains_offset _ (child_valid c) _ (by change _ < 64; omega)))
    · intro off fit p hit
      obtain ⟨j, hi, eq⟩ := hit
      subst p
      dsimp only at hi ⊢
      rw [saved, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact c.writeStack _ (child_contained c _ (caller_region_contains_offset _ (child_valid c) _ (by change _ < 64; omega)))
    · intro p hit
      obtain ⟨j, hi, eq⟩ := hit
      subst p
      dsimp only at hi ⊢
      exact win.link _ hi
    · intro off width low fit p hit
      obtain ⟨j, hi, eq⟩ := hit
      subst p
      dsimp only at hi ⊢
      let off0 := Crypto.BlsFpMul.Standard.x86ADXModulusOffset
      have eq : callee + BitVec.ofNat 64 off + BitVec.ofNat 64 j =
          (poolRegion true c.cpu .multiply).base + BitVec.ofNat 64 (off+j-off0) := by
        rw [← poolBase]
        change callee + BitVec.ofNat 64 off + BitVec.ofNat 64 j =
          (callee + BitVec.ofNat 64 off0) + BitVec.ofNat 64 (off+j-off0)
        rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
        congr 2
        dsimp [off0]
        omega
      rw [eq]
      exact pool_byte_access c .multiply _ (by change _ < 56; dsimp [off0]; omega)
  have shape : Crypto.BlsFpMul.X86_64.ADX.stackRegion entry = childSpill c.cpu := by
    unfold Crypto.BlsFpMul.X86_64.ADX.stackRegion
    rw [saved]
    rfl
  have numeric := native_result entry callee inputs (shape.symm ▸ child_valid c) valid
    (by rw [shape]; change (childSpill c.cpu).Disjoint (Crypto.BlsFp2Mul.fieldRegion (entry.regs.get .rdx)); rw [dst]; exact child_apart_destination c site)
    win.returnOK
  obtain ⟨events, path⟩ := fragment_replay (ops := stagedCode) image_checked (by simpa using pc)
    (placed.image .adx) (placed.code .adx) (call_grants inputs grants) numeric.live
  have effect : FieldWrite (backingMemory true .multiply entry) (byteView (execute stagedCode entry).mem)
      (entry.regs.get .rdx) (accumWords (reducedState entry)) := by
    rw [numeric.memory]
    exact FieldWrite.of_store _ _ _ valid
  have value := numeric.value
  rw [pack_words, pack_words] at value
  change _ = referenceValue (memoryWords (afterSave entry) (entry.regs.get .rdi)).value
    (memoryWords (afterSave entry) (entry.regs.get .rsi)).value at value
  rw [savedWordsA, savedWordsB] at value
  exact ⟨events, adx_family path,
    ⟨⟨_, effect, value, numeric.status, numeric.stack, numeric.returns, numeric.live⟩⟩,
    ⟨numeric.rbx, numeric.rbp, numeric.r12⟩, inputs, path.observes⟩

end adx

end Crypto.BlsFp2MulStandard.X86_64
