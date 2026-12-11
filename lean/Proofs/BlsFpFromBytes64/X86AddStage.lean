import Proofs.BlsFpFromBytes64.X86ChildMemory
import Proofs.BlsFpAdd.X86StandardEntryPath

namespace Crypto.BlsFpFromBytes64.X86_64

variable {profile : Profile}

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.BlsFpAdd.X86_64.Standard (EntryGrants Boundary entryMoves prefix_effect constantAddr x86ModulusOffset)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.BlsFpNeg (modulus)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)

theorem child_add_grants {base : Val} (c : Invocation profile base) {t u : Cpu}
    (fixed : Pointers c.cpu t) (call : Entered .sum base t u) :
    EntryGrants (Image.add.address base) c.authority u := by
  obtain ⟨dst, left, right⟩ := child_pointers fixed call
  have sp : u.regs.get .rsp = (nestedLink c.cpu).base := child_return_slot fixed call
  refine ⟨(c.codeAuthority .add).code, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j inside
    rw [show u.regs.get .rdi = (childLeft c.cpu .sum).base from left]
    exact child_left_read c .sum _ (caller_region_contains_offset _ (child_left_valid c .sum) _ inside)
  · intro j inside
    rw [show u.regs.get .rsi = (childRight base c.cpu .sum).base from right]
    exact child_right_read c .sum _ (caller_region_contains_offset _ (child_right_valid c .sum) _ inside)
  · intro j inside
    exact c.readTable .addModulus _ (caller_region_contains_offset _ (c.tableValid .addModulus) _ inside)
  · intro j inside
    rw [show u.regs.get .rdx = (output c.cpu).base from dst]
    exact c.writeOutput _ (caller_region_contains_offset _ c.outputValid _ inside)
  · intro j inside
    rw [show u.regs.get .rdx = (output c.cpu).base from dst]
    exact c.readOutput _ (caller_region_contains_offset _ c.outputValid _ inside)
  · intro j inside
    rw [sp]
    exact c.readStack _ (link_inside c _ (caller_region_contains_offset _ (link_region_valid c) _ inside))

theorem child_add_boundary {base : Val} (c : Invocation profile base) {t u : Cpu}
    (fixed : Pointers c.cpu t) (call : Entered .sum base t u)
    (left : (memoryWords u (u.regs.get .rdi)).value < modulus)
    (right : (memoryWords u (u.regs.get .rsi)).value < modulus)
    (pool : memoryWords u (tableRegion base .addModulus profile).base = Crypto.BlsFpNeg.modulusWords) :
    Boundary (execute entryMoves u) := by
  obtain ⟨rdi, rsi, rdx, rsp, mem, _, pc⟩ := prefix_effect u call.live
  have addr : constantAddr (execute entryMoves u) = (tableRegion base .addModulus profile).base := by
    rw [constantAddr, pc, call.pc, BitVec.add_assoc]
    rfl
  have dst : u.regs.get .rdx = (output c.cpu).base := (child_pointers fixed call).1
  have words (p : Val) : memoryWords (execute entryMoves u) p = memoryWords u p := by
    simp [memoryWords, mem]
  refine ⟨?_, ?_, by rw [addr, words]; exact pool, ?_, ?_, ?_⟩
  · rw [rsi, words]; exact left
  · rw [rdx, words]; exact right
  · intro i
    rw [addr, rdi, dst]
    exact caller_outside_delta _ c.outputValid _
      (fun h => c.outputTable .addModulus _ ⟨h, caller_region_contains_offset _ (c.tableValid .addModulus) _ i.isLt⟩)
  · intro i
    rw [rsp, child_return_slot fixed call, rdi, dst]
    exact caller_outside_delta _ c.outputValid _
      (fun h => c.stackOutput _ ⟨link_inside c _ (caller_region_contains_offset _ (link_region_valid c) _ i.isLt), h⟩)

  · rw [rsp, mem]; exact return_canonical c call

end Crypto.BlsFpFromBytes64.X86_64
