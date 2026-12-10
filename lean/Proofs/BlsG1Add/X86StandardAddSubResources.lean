import Proofs.BlsG1Add.X86StandardAddSub
import Proofs.BlsG1Add.X86StandardPool

set_option autoImplicit false
set_option maxRecDepth 18000

namespace Crypto.BlsG1Add.Standard.X86_64
open X86 Crypto.Baseline
open Crypto.BlsG1Add
open Crypto.BlsG1Double (Operation)
open Crypto.BlsG1Add.X86_64
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.BlsFpNeg (modulus modulusWords)


private theorem exact_add_pool (base : Val) :
    (poolRegion base .add).base = Image.add.address base + BitVec.ofNat 64 Crypto.BlsFpAdd.StandardImage.x86ModulusOffset := by
  simp only [poolRegion, Image.address, BitVec.add_assoc]
  rfl

private theorem exact_sub_pool (base : Val) :
    (poolRegion base .sub).base = Image.sub.address base + BitVec.ofNat 64 Crypto.BlsFpSub.StandardImage.x86ModulusOffset := by
  simp only [poolRegion, Image.address, BitVec.add_assoc]
  rfl

theorem add_grants {base : Val} (c : Invocation base) {i : Fin 15} {a b : Operand} {s : Cpu}
    (atLeaf : AtLeaf (layout c.cpu) ⟨.add,i,a,b⟩ s) :
    Crypto.BlsFpAdd.X86_64.Standard.EntryGrants (Image.add.address base) c.authority s := by
  refine ⟨(c.codeRights .add).code, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j fit; rw [atLeaf.left]
    exact (region_operand c a).2 _ (caller_region_contains_offset _ (region_operand c a).1 j (by cases a <;> exact fit))
  · intro j fit; rw [atLeaf.right]
    exact (region_operand c b).2 _ (caller_region_contains_offset _ (region_operand c b).1 j (by cases b <;> exact fit))
  · intro j fit; rw [← exact_add_pool]
    exact c.readPool .add _ (caller_region_contains_offset _ (c.poolValid .add) j fit)
  · intro j fit; rw [atLeaf.destination]
    exact result_write c i _ (caller_region_contains_offset _ (workSlot_valid (layout_valid c) i) j fit)
  · intro j fit; rw [atLeaf.destination]
    exact result_read c i _ (caller_region_contains_offset _ (workSlot_valid (layout_valid c) i) j fit)
  · intro j fit; rw [atLeaf.stack, ← call_base]
    exact call_slot_read c _ (caller_region_contains_offset _ (call_slot_valid c) j fit)

theorem sub_grants {base : Val} (c : Invocation base) {i : Fin 15} {a b : Operand} {s : Cpu}
    (atLeaf : AtLeaf (layout c.cpu) ⟨.sub,i,a,b⟩ s) :
    Crypto.BlsFpSub.X86_64.Standard.EntryGrants (Image.sub.address base) c.authority s := by
  refine ⟨(c.codeRights .sub).code, ?_, ?_, ?_, ?_, ?_⟩
  · intro j fit; rw [atLeaf.left]
    exact (region_operand c a).2 _ (caller_region_contains_offset _ (region_operand c a).1 j (by cases a <;> exact fit))
  · intro j fit; rw [atLeaf.right]
    exact (region_operand c b).2 _ (caller_region_contains_offset _ (region_operand c b).1 j (by cases b <;> exact fit))
  · intro j fit; rw [← exact_sub_pool]
    exact c.readPool .sub _ (caller_region_contains_offset _ (c.poolValid .sub) j fit)
  · intro j fit; rw [atLeaf.destination]
    exact result_write c i _ (caller_region_contains_offset _ (workSlot_valid (layout_valid c) i) j fit)
  · intro j fit; rw [atLeaf.stack, ← call_base]
    exact call_slot_read c _ (caller_region_contains_offset _ (call_slot_valid c) j fit)


private theorem link_outside {base : Val} (c : Invocation base) {stage : Stage} {s : Cpu}
    (whereAt : AtLeaf (layout c.cpu) stage s) (j : Fin 8) :
    48 ≤ (s.regs.get .rsp + BitVec.ofNat 64 j.val - s.regs.get .rdx).toNat := by
  rw [whereAt.stack, ← call_base, whereAt.destination]
  exact call_slot_outside c stage.output j

private theorem constant_outside {base : Val} (c : Invocation base) {stage : Stage} {s : Cpu}
    (whereAt : AtLeaf (layout c.cpu) stage s) (op : Operation) (j : Nat)
    (fits : j < (poolRegion base op).bytes) :
    48 ≤ ((poolRegion base op).base + BitVec.ofNat 64 j - s.regs.get .rdx).toNat := by
  rw [whereAt.destination]
  apply caller_outside_delta _ (workSlot_valid (layout_valid c) stage.output)
  intro hit
  exact result_pool c stage.output op _ ⟨hit, caller_region_contains_offset _ (c.poolValid op) j fits⟩

theorem add_boundary {base : Val} (c : Invocation base) {i : Fin 15} {a b : Operand} {s : Cpu}
    (whereAt : AtLeaf (layout c.cpu) ⟨.add,i,a,b⟩ s)
    (pc : s.rip = Image.add.address base) (live : s.ms = none)
    (pool : memoryWords s (poolRegion base .add).base = modulusWords)
    (left : (memoryWords s (s.regs.get .rdi)).value < modulus)
    (right : (memoryWords s (s.regs.get .rsi)).value < modulus)
    (ret : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    Crypto.BlsFpAdd.X86_64.Standard.Boundary (execute Crypto.BlsFpAdd.X86_64.Standard.entryMoves s) := by
  obtain ⟨dst, l, r, sp, mem, _, epc⟩ := Crypto.BlsFpAdd.X86_64.Standard.prefix_effect s live
  have table : Crypto.BlsFpAdd.X86_64.Standard.constantAddr
      (execute Crypto.BlsFpAdd.X86_64.Standard.entryMoves s) = (poolRegion base .add).base := by
    unfold Crypto.BlsFpAdd.X86_64.Standard.constantAddr
    rw [epc,pc,exact_add_pool]
    simp only [Crypto.BlsFpAdd.X86_64.Standard.x86ModulusOffset, Crypto.BlsFpAdd.StandardImage.x86ModulusOffset]
    bv_omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [memoryWords,mem,l] using left
  · simpa only [memoryWords,mem,r] using right
  · simpa only [memoryWords,mem,table] using pool
  · intro j; rw [table,dst]; exact constant_outside c whereAt .add j.val j.isLt
  · intro j; rw [sp,dst]; exact link_outside c whereAt j
  · simpa only [mem,sp] using ret


theorem sub_boundary {base : Val} (c : Invocation base) {i : Fin 15} {a b : Operand} {s : Cpu}
    (whereAt : AtLeaf (layout c.cpu) ⟨.sub,i,a,b⟩ s)
    (pc : s.rip = Image.sub.address base) (live : s.ms = none)
    (pool : memoryWords s (poolRegion base .sub).base = modulusWords)
    (ret : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    Crypto.BlsFpSub.X86_64.Standard.Boundary (execute Crypto.BlsFpSub.X86_64.Standard.entryMoves s) := by
  obtain ⟨dst, l, r, sp, mem, _, epc⟩ := Crypto.BlsFpSub.X86_64.Standard.prefix_effect s live
  have table : Crypto.BlsFpSub.X86_64.Standard.modulusAddress
      (execute Crypto.BlsFpSub.X86_64.Standard.entryMoves s).rip = (poolRegion base .sub).base := by
    unfold Crypto.BlsFpSub.X86_64.Standard.modulusAddress
    rw [epc,pc,exact_sub_pool]
    simp only [Crypto.BlsFpSub.X86_64.Standard.x86ModulusOffset, Crypto.BlsFpSub.StandardImage.x86ModulusOffset]
    bv_omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [memoryWords,mem,table] using pool
  · intro j k
    rw [table,dst,BitVec.add_assoc, ← BitVec.ofNat_add]
    exact constant_outside c whereAt .sub _ (by have := j.isLt; have := k.isLt; change _ < 48; omega)
  · intro j; rw [sp,dst]; exact link_outside c whereAt j
  · simpa only [mem,sp] using ret

end Crypto.BlsG1Add.Standard.X86_64
