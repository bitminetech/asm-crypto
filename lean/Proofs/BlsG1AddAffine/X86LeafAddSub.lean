import Proofs.BlsG1AddAffine.X86LeafWindows
import Proofs.BlsG1AddAffine.X86AddSub
import Proofs.BlsFp2Mul.X86ScalarRegisters

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1AddAffine.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.BlsFp2Mul.X86_64 (ScalarResult CapturedRegisters addition_value subtraction_value
  addition_registers subtraction_registers)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)

attribute [local irreducible] execute

theorem exact_constants (base : Val) :
    (poolRegion base).base = Image.add.address base + BitVec.ofNat 64 Crypto.BlsFpAdd.x86ModulusOffset ∧
    (poolRegion base).base = Image.sub.address base + BitVec.ofNat 64 Crypto.BlsFpSub.x86ModulusOffset := by
  simp only [poolRegion, Image.address, BitVec.add_assoc]
  exact ⟨rfl,rfl⟩

private theorem result_valid {base : Val} (c : Invocation base) {stage : Stage} {s : Cpu}
    (whereAt : AtLeaf (layout c.cpu) stage s) : (Crypto.BlsFp2Mul.fieldRegion (s.regs.get .rdi)).Valid := by
  rw [whereAt.destination]
  exact workSlot_valid (layout_valid c) stage.output

private theorem link_outside {base : Val} (c : Invocation base) {stage : Stage} {s : Cpu}
    (whereAt : AtLeaf (layout c.cpu) stage s) (j : Fin 8) :
    48 ≤ (s.regs.get .rsp + BitVec.ofNat 64 j.val - s.regs.get .rdi).toNat := by
  rw [whereAt.stack, ← call_base, whereAt.destination]
  exact call_slot_outside c stage.output j

private theorem constant_outside {base : Val} (c : Invocation base) {stage : Stage} {s : Cpu}
    (whereAt : AtLeaf (layout c.cpu) stage s) (j : Nat) (fits : j < 56) :
    48 ≤ ((poolRegion base).base + BitVec.ofNat 64 j - s.regs.get .rdi).toNat := by
  rw [whereAt.destination]
  apply caller_outside_delta _ (workSlot_valid (layout_valid c) stage.output)
  intro hit
  exact result_pool c stage.output _ ⟨hit, caller_region_contains_offset _ c.poolValid j (by change j < 104; omega)⟩

theorem run_add {base : Val} (c : Invocation base) {i : Fin 13} {a b : Operand} {s : Cpu}
    (whereAt : AtLeaf (layout c.cpu) ⟨.add,i,a,b⟩ s) (placed : Placed base s)
    (pc : s.rip = Image.add.address base) (live : s.ms = none)
    (pool : memoryWords s (poolRegion base).base = modulusWords)
    (left : (memoryWords s (s.regs.get .rsi)).value < modulus)
    (right : (memoryWords s (s.regs.get .rdx)).value < modulus)
    (wx : ∀ p, c.authority.executable p → ¬c.authority.writable p)
    (ret : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let out := execute Crypto.BlsFpAdd.X86_64.code s
    ∃ trace, LinkedReplay (family base) c.authority s trace out ∧
      Crypto.P256.ModAdd.X86_64.Replay Crypto.BlsFpAdd.x86Instructions (Image.add.address base)
        c.authority s Crypto.BlsFpAdd.X86_64.code trace out ∧
      Nonempty (ScalarResult .add s out) ∧ CapturedRegisters s out := by
  have table : Crypto.BlsFpAdd.X86_64.constantAddr s = (poolRegion base).base := by
    unfold Crypto.BlsFpAdd.X86_64.constantAddr
    rw [pc, ← (exact_constants base).1]
  have boundary : Crypto.BlsFpAdd.X86_64.Boundary s := by
    refine ⟨left,right,table ▸ pool,?_,link_outside c whereAt,ret⟩
    intro j
    rw [table]
    exact constant_outside c whereAt _ (by have := j.isLt; omega)
  have grants : Crypto.BlsFpAdd.X86_64.Grants (Image.add.address base) c.authority 0 s := by
    refine ⟨(c.codeRights .add).code, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _ j h
      simp only [Crypto.BlsFpAdd.X86_64.inputAddr]
      change canonical (s.regs.get .rsi + BitVec.ofNat 64 j) = true ∧ c.authority.readable _
      rw [whereAt.left]
      exact (region_operand c a).2 _ (caller_region_contains_offset _ (region_operand c a).1 j (by cases a <;> exact h))
    · intro _ j h
      simp only [Crypto.BlsFpAdd.X86_64.rightAddr]
      change canonical (s.regs.get .rdx + BitVec.ofNat 64 j) = true ∧ c.authority.readable _
      rw [whereAt.right]
      exact (region_operand c b).2 _ (caller_region_contains_offset _ (region_operand c b).1 j (by cases b <;> exact h))
    · intro j fit
      rw [← (exact_constants base).1]
      exact c.readPool _ (caller_region_contains_offset _ c.poolValid j (by change j < 104; omega))
    · intro j h
      simp only [Crypto.BlsFpAdd.X86_64.resultAddr]
      change canonical (s.regs.get .rdi + BitVec.ofNat 64 j) = true ∧ c.authority.writable _
      rw [whereAt.destination]
      exact result_write c i _ (caller_region_contains_offset _ (workSlot_valid (layout_valid c) i) _ h)
    · intro j h
      -- The leaf reads its preliminary sum from the exclusive work slot.
      simp only [Crypto.BlsFpAdd.X86_64.resultAddr]
      change canonical (s.regs.get .rdi + BitVec.ofNat 64 j) = true ∧ c.authority.readable _
      rw [whereAt.destination]
      exact result_read c i _ (caller_region_contains_offset _ (workSlot_valid (layout_valid c) i) _ h)
    · intro j h
      simp only [Crypto.BlsFpAdd.X86_64.stackAddr]
      change canonical (s.regs.get .rsp + BitVec.ofNat 64 j) = true ∧ c.authority.readable _
      rw [whereAt.stack,← call_base]
      exact call_slot_read c _ (caller_region_contains_offset _ (call_slot_valid c) _ h)
  obtain ⟨trace,path,leaf,_⟩ := execute_add (placed.images .add) pc live boundary grants wx
  exact ⟨trace,path,leaf,addition_value s live boundary (result_valid c whereAt),addition_registers s live⟩

theorem run_sub {base : Val} (c : Invocation base) {i : Fin 13} {a b : Operand} {s : Cpu}
    (whereAt : AtLeaf (layout c.cpu) ⟨.sub,i,a,b⟩ s) (placed : Placed base s)
    (pc : s.rip = Image.sub.address base) (live : s.ms = none)
    (pool : memoryWords s (poolRegion base).base = modulusWords)
    (left : (memoryWords s (s.regs.get .rsi)).value < modulus)
    (right : (memoryWords s (s.regs.get .rdx)).value < modulus)
    (wx : ∀ p, c.authority.executable p → ¬c.authority.writable p)
    (ret : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let out := execute Crypto.BlsFpSub.X86_64.program s
    ∃ trace, LinkedReplay (family base) c.authority s trace out ∧
      Crypto.X86_64.FieldReplay.Replay Image.sub.decoder Crypto.BlsFpSub.x86Instructions
        (Image.sub.address base) c.authority s Crypto.BlsFpSub.X86_64.program trace out ∧
      Nonempty (ScalarResult .subtract s out) ∧ CapturedRegisters s out := by
  have table : Crypto.BlsFpSub.X86_64.modulusAddress s.rip = (poolRegion base).base := by
    unfold Crypto.BlsFpSub.X86_64.modulusAddress
    rw [pc, ← (exact_constants base).2]
  have apart : Crypto.BlsFpSub.X86_64.PoolOutside s := by
    intro j k
    rw [table,BitVec.add_assoc, ← BitVec.ofNat_add]
    exact constant_outside c whereAt _ (by have := j.isLt; have := k.isLt; omega)
  have grants : Crypto.BlsFpSub.X86_64.Grants (Image.sub.address base) c.authority 0 s := by
    refine ⟨(c.codeRights .sub).code, ?_, ?_, ?_, ?_, ?_⟩
    · intro _ j h
      simp only [Crypto.BlsFpSub.X86_64.inputAddr]
      change canonical (s.regs.get .rsi + BitVec.ofNat 64 j) = true ∧ c.authority.readable _
      rw [whereAt.left]
      exact (region_operand c a).2 _ (caller_region_contains_offset _ (region_operand c a).1 j (by cases a <;> exact h))
    · intro _ j h
      simp only [Crypto.BlsFpSub.X86_64.rightAddr]
      change canonical (s.regs.get .rdx + BitVec.ofNat 64 j) = true ∧ c.authority.readable _
      rw [whereAt.right]
      exact (region_operand c b).2 _ (caller_region_contains_offset _ (region_operand c b).1 j (by cases b <;> exact h))
    · intro j fit
      rw [← (exact_constants base).2]
      exact c.readPool _ (caller_region_contains_offset _ c.poolValid j (by change j < 104; omega))
    · intro j h
      simp only [Crypto.BlsFpSub.X86_64.resultAddr]
      change canonical (s.regs.get .rdi + BitVec.ofNat 64 j) = true ∧ c.authority.writable _
      rw [whereAt.destination]
      exact result_write c i _ (caller_region_contains_offset _ (workSlot_valid (layout_valid c) i) _ h)
    · intro j h
      simp only [Crypto.BlsFpSub.X86_64.stackAddr]
      change canonical (s.regs.get .rsp + BitVec.ofNat 64 j) = true ∧ c.authority.readable _
      rw [whereAt.stack,← call_base]
      exact call_slot_read c _ (caller_region_contains_offset _ (call_slot_valid c) _ h)
  have value : memoryWords s (Crypto.BlsFpSub.X86_64.modulusAddress s.rip) = modulusWords := table ▸ pool
  obtain ⟨trace,path,leaf,memory,alive,returnPC,stack⟩ := execute_subtract (placed.images .sub)
    pc live value apart (link_outside c whereAt) ret grants wx
  exact ⟨trace,path,leaf,subtraction_value memory rfl left right stack returnPC alive (result_valid c whereAt),
    subtraction_registers s live⟩

end Crypto.BlsG1AddAffine.X86_64
