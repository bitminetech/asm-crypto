import Proofs.BlsFpFromBytes64.X86ChildMemory
import Proofs.BlsFpAdd.X86Equal

namespace Crypto.BlsFpFromBytes64.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.BlsFpAdd.X86_64 (Grants Boundary inputAddr rightAddr resultAddr stackAddr constantAddr)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.BlsFpNeg (modulus)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)

theorem child_add_grants {base : Val} (c : Invocation base) {t u : Cpu}
    (fixed : Pointers c.cpu t) (call : Entered .sum base t u) :
    Grants (Image.add.address base) c.authority 0 u := by
  obtain ⟨dst, left, right⟩ := child_pointers fixed call
  have sp : stackAddr u = (nestedLink c.cpu).base := child_return_slot fixed call
  refine ⟨(c.codeAuthority .add).code, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ j inside
    rw [show inputAddr u = (childLeft c.cpu .sum).base from left]
    exact child_left_read c .sum _ (caller_region_contains_offset _ (child_left_valid c .sum) _ inside)
  · intro _ j inside
    rw [show rightAddr u = (childRight base c.cpu .sum).base from right]
    exact child_right_read c .sum _ (caller_region_contains_offset _ (child_right_valid c .sum) _ inside)
  · intro j inside
    exact c.readTable .addModulus _ (caller_region_contains_offset _ (c.tableValid .addModulus) _ inside)
  · intro j inside
    rw [show resultAddr u = (output c.cpu).base from dst]
    exact c.writeOutput _ (caller_region_contains_offset _ c.outputValid _ inside)
  · intro j inside
    rw [show resultAddr u = (output c.cpu).base from dst]
    exact c.readOutput _ (caller_region_contains_offset _ c.outputValid _ inside)
  · intro j inside
    rw [sp]
    exact c.readStack _ (link_inside c _ (caller_region_contains_offset _ (link_region_valid c) _ inside))

theorem child_add_boundary {base : Val} (c : Invocation base) {t u : Cpu}
    (fixed : Pointers c.cpu t) (call : Entered .sum base t u)
    (left : (memoryWords u (inputAddr u)).value < modulus)
    (right : (memoryWords u (rightAddr u)).value < modulus)
    (pool : memoryWords u (tableRegion base .addModulus).base = Crypto.BlsFpNeg.modulusWords) :
    Boundary u := by
  have addr : constantAddr u = (tableRegion base .addModulus).base := by
    change u.rip + BitVec.ofNat 64 Crypto.BlsFpAdd.x86ModulusOffset = _
    rw [call.pc]
    rfl
  have dst : u.regs.get .rdi = (output c.cpu).base := (child_pointers fixed call).1
  refine ⟨left, right, by rw [addr]; exact pool, ?_, ?_, return_canonical c call⟩
  · intro i
    rw [addr, dst]
    exact caller_outside_delta _ c.outputValid _
      (fun h => c.outputTable .addModulus _ ⟨h, caller_region_contains_offset _ (c.tableValid .addModulus) _ i.isLt⟩)
  · intro i
    rw [child_return_slot fixed call, dst]
    exact caller_outside_delta _ c.outputValid _
      (fun h => c.stackOutput _ ⟨link_inside c _ (caller_region_contains_offset _ (link_region_valid c) _ i.isLt), h⟩)

end Crypto.BlsFpFromBytes64.X86_64
