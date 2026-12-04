import Proofs.AES128GHASH.RISCV64.DataGrants
import Proofs.AES128GHASH.RISCV64.CallCode

namespace AES128GHASH.RV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.Poly1305.RISCV64 (CodeGrants)

attribute [local irreducible] runDecoded

private theorem prepare_grants (s : CPU)
    (readable : ∀ i < 16, (Access.read (s.reg 12#5 + BitVec.ofNat 64 i) .byte).permitted s.mem = true) :
    OperandGrants (prepareBlock.map GhashOp.aes) s := by
  let first := runDecoded firstLoad s
  let mixed := runDecoded (mixWord 14) first
  let second := runDecoded secondLoad mixed
  let prepInput := runDecoded (mixWord 15) second
  have layout : LoadRegs 5 12 31 := ⟨by decide, by decide, by decide, by decide, by decide⟩
  have grantsFirst : OperandGrants (firstLoad.map GhashOp.aes) s := by
    apply load_be_grants _ _ _ _ _ layout
    intro i inside
    change (Access.read (s.reg 12#5 + 0#64 + BitVec.ofNat 64 i) .byte).permitted s.mem = true
    rw [BitVec.add_zero]
    exact readable i (by omega)
  have guards : (List.map GhashOp.aes (mixWord 14)).all GhashOp.fetchOnly = true := by decide +kernel
  have grantsMix : OperandGrants ((mixWord 14).map GhashOp.aes) first := register_grants guards first
  have firstReady := read_be_effect s 5 12 31 0 layout 7
  have firstPointer : first.reg 12#5 = s.reg 12#5 := firstReady.2.1
  have firstMemory : first.mem = s.mem := firstReady.2.2.1
  have mixPointer : mixed.reg 12#5 = first.reg 12#5 := by
    change (runDecoded (mixWord 14) first).reg 12#5 = first.reg 12#5
    have convert : runDecoded (mixWord 14) first = Crypto.AES128CTR.RISCV64.runDecoded (mixWord 14) first := by
      simp only [runDecoded, Crypto.AES128CTR.RISCV64.runDecoded]
    rw [convert]
    apply Crypto.AES128CTR.RISCV64.run_keeps_register
    intro op inside
    have h : (mixWord 14).all (fun item => decide (item.registerTarget ≠ some 12#5)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp h op inside)
  have mixMemory : mixed.mem = first.mem := by
    have h : (runGhash ((mixWord 14).map GhashOp.aes) first).mem = first.mem := by
      obtain ⟨op, only⟩ : ∃ op : GhashOp, (mixWord 14).map GhashOp.aes = [op] := by
        unfold mixWord
        exact ⟨_, rfl⟩
      simp only [only, List.all_cons, List.all_nil, Bool.and_true] at guards
      rw [only]
      exact (op.register_effect guards first).2
    rw [map_run] at h
    exact h
  have grantsSecond : OperandGrants (secondLoad.map GhashOp.aes) mixed := by
    apply load_be_grants _ _ _ _ _ layout
    intro i inside
    change (Access.read (mixed.reg 12#5 + 8#64 + BitVec.ofNat 64 i) .byte).permitted mixed.mem = true
    rw [mixPointer, firstPointer, mixMemory, firstMemory]
    have address : s.reg 12#5 + 8#64 + BitVec.ofNat 64 i =
        s.reg 12#5 + BitVec.ofNat 64 (8 + i) := by
      change s.reg 12#5 + BitVec.ofNat 64 8 + BitVec.ofNat 64 i = _
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [address]
    exact readable _ (by omega)
  have guards15 : ((mixWord 15).map GhashOp.aes).all GhashOp.fetchOnly = true := by decide +kernel
  have grantsMix15 : OperandGrants ((mixWord 15).map GhashOp.aes) second := register_grants guards15 second
  have guardsInit : (initMultiply.map GhashOp.aes).all GhashOp.fetchOnly = true := by decide +kernel
  have grantsInit : OperandGrants (initMultiply.map GhashOp.aes) prepInput := register_grants guardsInit prepInput
  have fold (a b : List Crypto.AES128CTR.RISCV64.Op) (start : CPU) :
      runDecoded (a ++ b) start = runDecoded b (runDecoded a start) := by
    simp only [runDecoded, List.foldl_append]
  unfold prepareBlock
  rw [operand_grants_map_append, operand_grants_map_append, operand_grants_map_append,
    operand_grants_map_append]
  simp only [fold]
  exact ⟨⟨⟨⟨grantsFirst, grantsMix⟩, grantsSecond⟩, grantsMix15⟩, grantsInit⟩

private theorem prepare_links :
    checkMemoryFragment 0x15c (prepareBlock.map GhashOp.aes) = true := by decide +kernel

private theorem save_links :
    checkMemoryFragment 0x24c (saveProduct.map GhashOp.aes) = true := by decide +kernel

attribute [local irreducible] multiplyCode runMultiply

set_option maxRecDepth 8192 in
theorem replay_block {base : Addr} {s : CPU}
    (pc : s.pc = base + 0x15c#64) (image : loaded base s) (grants : CodeGrants imageBytes base s)
    (constant : hasReduction s)
    (readable : ∀ i < 16, (Access.read (s.reg 12#5 + BitVec.ofNat 64 i) .byte).permitted s.mem = true) :
    ∃ events, Replay base s blockCode events (runBlock s) := by
  let prepared := runDecoded prepareBlock s
  let processed := runMultiply prepared 128
  have layout := prepare_block_effect s
  have first := replay_memory_fragment prepare_links pc image grants (prepare_grants s readable)
  rw [map_run] at first
  have start : prepared.pc = base + 0x208#64 := by
    have moved : prepared.pc = s.pc + 172#64 := layout.2.2.1
    rw [moved, pc, BitVec.add_assoc]
    rfl
  have prepMem : prepared.mem = s.mem := layout.2.2.2.1
  have prepCode : loaded base prepared := by unfold loaded; rw [prepMem]; exact image
  have prepGrants : CodeGrants imageBytes base prepared := ⟨grants.align, by rw [prepMem]; exact grants.executable⟩
  have ready : hasReduction prepared := layout.2.2.2.2.trans constant
  have roundsReady : rounds prepared = 128#64 := layout.2.1
  obtain ⟨arithmeticEvents, middle⟩ := replay_multiply prepared 128 (by decide) start prepCode prepGrants ready roundsReady
  have product := multiply_effect prepared ready 128 128 (by decide) (by decide) roundsReady
  have stopped : processed.pc = base + 0x24c#64 := by
    have moved : processed.pc = prepared.pc + 68#64 := by simpa using product.2.2.2.2
    rw [moved, start, BitVec.add_assoc]
    rfl
  have resultMem : processed.mem = s.mem := product.2.2.1.trans prepMem
  have resultCode : loaded base processed := by unfold loaded; rw [resultMem]; exact image
  have resultGrants : CodeGrants imageBytes base processed := ⟨grants.align, by rw [resultMem]; exact grants.executable⟩
  have saveFree : (saveProduct.map GhashOp.aes).all GhashOp.fetchOnly = true := by decide +kernel
  have last := replay_memory_fragment save_links stopped resultCode resultGrants (register_grants saveFree processed)
  rw [map_run] at last
  refine ⟨observations (prepareBlock.map GhashOp.aes) s ++
    (arithmeticEvents ++ observations (saveProduct.map GhashOp.aes) processed), ?_⟩
  unfold blockCode runBlock
  exact first.append (middle.append last)

#print axioms replay_block
end AES128GHASH.RV64
