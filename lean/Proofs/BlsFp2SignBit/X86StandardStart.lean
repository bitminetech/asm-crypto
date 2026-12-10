import Proofs.BlsFp2SignBit.X86StandardPrepareComponent
import Proofs.BlsFp2SignBit.X86StandardWrapperTrace

namespace Crypto.BlsFp2SignBit.X86_64.StandardCall

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Event read64_write64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ARM64.Imported (caller_region_contains_offset)

variable {base : Val} (c : Invocation base)

def transfer (s : Cpu) (target resume : Val) : Cpu := {s with
  mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) resume
  regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
  rip := target}

theorem transfer_return (s : Cpu) (target resume : Val) :
    (transfer s target resume).mem.readSize .q (stack (transfer s target resume)) = resume := by
  simp only [transfer, stack, Regs.get_set_same, read64_write64]

theorem transfer_stack (s : Cpu) (target resume : Val) :
    stack (transfer s target resume) = stack s - 8#64 := by simp [transfer, stack, Regs.get_set_same]

theorem transfer_reg (s : Cpu) (target resume : Val) (r : GPR) (distinct : r ≠ .rsp) :
    (transfer s target resume).regs.get r = s.regs.get r := Regs.get_set_ne _ _ _ _ (Ne.symm distinct)

theorem Invocation.sign_canonical (c : Invocation base) : canonical (signBase base) = true := by
  let r := Image.sign .wrapper
  have bytes : 0 < (imageRegion base r).bytes := by
    change 0 < Crypto.Keccak256.byteLength Crypto.BlsFpSignBit.Standard.x86Instructions
    decide +kernel
  have address := caller_region_contains_offset _ (c.imageValid r) 0 bytes
  have grant := (c.imageRights r _ address).1
  simpa only [r, imageRegion, Image.address, Crypto.BlsFpSignBit.X86_64.StandardCall.Image.address, BitVec.add_zero] using grant

theorem Invocation.first_link_canonical (c : Invocation base) : canonical (firstLink base) = true :=
  (c.code_authority .wrapper).code 33 (by decide +kernel) |>.1

theorem Invocation.second_link_canonical (c : Invocation base) : canonical (secondLink base) = true :=
  (c.code_authority .wrapper).code 50 (by decide +kernel) |>.1

def calledFirst (c : Invocation base) := transfer (entered c.cpu) (signBase base) (firstLink base)

private theorem site (c : Invocation base) : (entered c.cpu).rip = base + 28#64 := by
  rw [(first_facts c.cpu).pc, c.pc]

private theorem enters_child (c : Invocation base) : step firstCall (entered c.cpu) = calledFirst c :=
  first_edge _ (site c) ((first_facts c.cpu).live.trans c.live) c.sign_canonical

private theorem shape_first (c : Invocation base) : CallRegisters c false (calledFirst c) := by
  have shape := first_facts c.cpu
  refine ⟨rfl, shape.live.trans c.live, ?_, ?_, ?_, ?_⟩
  · rw [calledFirst, transfer_stack, show stack (entered c.cpu) = _ from shape.stack, stack, BitVec.sub_sub]
    rfl
  · rw [calledFirst, transfer_reg _ _ _ _ (by decide), shape.low]
    simp [coefficient, Crypto.HMACSHA256.regionSlice, inputRegion]
  · rw [calledFirst, transfer_reg _ _ _ _ (by decide), shape.scratch, local_sign_address]
    rfl
  · rw [calledFirst, transfer_return]
    exact c.first_link_canonical

theorem first_native (c : Invocation base) : ∃ seen, LinkedReplay (family base) c.authority c.cpu seen (calledFirst c) ∧
    ChildPoint c false (calledFirst c) ∧
    seen = observations beforeFirst c.cpu ++ [callEvent (entered c.cpu) firstCall] := by
  have ready := first_facts c.cpu
  have live : (entered c.cpu).ms = none := ready.live.trans c.live
  have run := fragment_replay prefix_checked (by simpa using c.pc) (c.images .wrapper) (c.code_authority .wrapper)
    (fun _ seen _ a p bytes => c.first_grants seen a p bytes) (by rw [first_entry _ c.live]; exact live)
  rw [first_entry _ c.live] at run
  have image := run.keeps_code (c.code_authority .wrapper) (c.images .wrapper)
  have edge := first_native_edge (site c) live image (c.code_authority .wrapper) (c.link_writable _ ready.stack)
  rw [enters_child c] at edge
  have path := run.append edge
  exact ⟨_, path, component_ready path (shape_first c), rfl⟩

theorem first_output_pointer (c : Invocation base) : (calledFirst c).regs.get .rbx = c.cpu.regs.get .rsi :=
  (transfer_reg _ _ _ _ (by decide)).trans (first_facts c.cpu).destination

theorem first_input_pointer (c : Invocation base) : (calledFirst c).regs.get .rbp = c.cpu.regs.get .rdi :=
  (transfer_reg _ _ _ _ (by decide)).trans (first_facts c.cpu).input

theorem first_return_slot (c : Invocation base) : (calledFirst c).mem.readSize .q (stack (calledFirst c)) = firstLink base :=
  transfer_return _ _ _

end Crypto.BlsFp2SignBit.X86_64.StandardCall
