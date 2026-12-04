import Proofs.BlsG1Neg.X86Scope
import Proofs.BlsG1Neg.X86Prefix
import Proofs.BlsG1Neg.X86CopyMemory
import Proofs.HMACSHA256.X86FrameMemory

namespace Crypto.BlsG1Neg.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsG1Neg.ARM64 (coordinate coordinateRegion coordinate_valid coordinate_inside)
open Crypto.HMACSHA256.X86_64 (enteredFrame entered_frame_stack frame_saved_memory pushedMemory entered_frame_live)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

def writeCoordinate (m : Arm64.Memory) (src dst : Val) : Arm64.Memory :=
  writeWords m dst (fun i => m.read64 (src + BitVec.ofNat 64 (8 * i))) 6

private theorem coordinate_zero (p : Val) : coordinate p 0 = p := BitVec.add_zero p

theorem framed_public (s : Cpu) :
    (framed s).regs.get .rbx = source s ∧ (framed s).regs.get .rbp = destination s ∧
    (framed s).regs.get .rsp = stack s - 56#64 ∧ (framed s).ms = s.ms := by
  let frame := enteredFrame .key s
  refine ⟨?_, ?_, ?_, entered_frame_live .key s⟩
  · change ((frame.regs.set .rbx (source s)).set .rbp (destination s)).get .rbx = source s
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rbp ≠ .rbx), Regs.get_set_same]
  · change ((frame.regs.set .rbx (source s)).set .rbp (destination s)).get .rbp = destination s
    exact Regs.get_set_same _ _ _
  · change ((frame.regs.set .rbx (source s)).set .rbp (destination s)).get .rsp = stack s - 56#64
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rbp ≠ .rsp),
      Regs.get_set_ne _ _ _ _ (by decide : GPR.rbx ≠ .rsp)]
    change (enteredFrame .key s).regs.get .rsp = _
    rw [entered_frame_stack, BitVec.sub_sub]
    rfl

structure Prepared {base : Val} (c : Invocation base) : Prop where
  pc : (prepared c.cpu).rip = callPC base
  live : (prepared c.cpu).ms = none
  stack : (prepared c.cpu).regs.get .rsp = stack c.cpu - 56#64
  source : (prepared c.cpu).regs.get .rsi = coordinate (X86_64.source c.cpu) 1
  destination : (prepared c.cpu).regs.get .rdi = coordinate (X86_64.destination c.cpu) 1
  memory : byteView (prepared c.cpu).mem =
    writeCoordinate (writeCoordinate (byteView (pushedMemory c.cpu 6)) (X86_64.source c.cpu) (X86_64.destination c.cpu))
      (coordinate (X86_64.source c.cpu) 2) (coordinate (X86_64.destination c.cpu) 2)

private theorem memoryCopied {base : Val} (c : Invocation base) (i : Fin 3) (m : Mem) :
    byteView (copiedMemory 6 m (coordinate (source c.cpu) i) (coordinate (destination c.cpu) i)) =
      writeCoordinate (byteView m) (coordinate (source c.cpu) i) (coordinate (destination c.cpu) i) := by
  apply copied_words_memory 6
  · exact coordinate_valid c.sourceExtent i
  · exact coordinate_valid c.destinationExtent i
  · intro p h
    exact c.disjoint p ⟨coordinate_inside c.sourceExtent i h.1, coordinate_inside c.destinationExtent i h.2⟩

private theorem first_stage (s : Cpu) (live : s.ms = none) :
    CoordinateCopied (framed s) (firstCopy s) 0 3 :=
  coordinate_copy _ _ _ ((framed_public s).2.2.2.trans live)

private theorem second_stage (s : Cpu) (live : s.ms = none) :
    CoordinateCopied (firstCopy s) (secondCopy s) 96 4 :=
  coordinate_copy _ _ _ (first_stage s live).live

private theorem stage_keeps (r : GPR) (a : r ≠ .rax) (b : r ≠ .rcx) (d : r ≠ .rdx)
    (s : Cpu) (live : s.ms = none) :
    (secondCopy s).regs.get r = (framed s).regs.get r :=
  ((second_stage s live).kept r a b d).trans ((first_stage s live).kept r a b d)

private theorem set_arguments_memory (s : Cpu) : (setArguments s).mem = s.mem := rfl
private theorem set_arguments_live (s : Cpu) : (setArguments s).ms = s.ms := rfl
private theorem set_arguments_pc (s : Cpu) : (setArguments s).rip = s.rip + 8#64 := rfl

set_option maxRecDepth 8192 in
private theorem memory_prepared {base : Val} (c : Invocation base) :
    byteView (prepared c.cpu).mem =
      writeCoordinate (writeCoordinate (byteView (pushedMemory c.cpu 6)) (source c.cpu) (destination c.cpu))
        (coordinate (source c.cpu) 2) (coordinate (destination c.cpu) 2) := by
  let s := c.cpu
  obtain ⟨src, dst, _, _⟩ := framed_public s
  have x := first_stage s c.live
  have z := second_stage s c.live
  have srcX := (x.kept .rbx (by decide) (by decide) (by decide)).trans src
  have dstX := (x.kept .rbp (by decide) (by decide) (by decide)).trans dst
  have xMemory : (firstCopy s).mem = copiedMemory 6 (framed s).mem (coordinate (source s) 0)
      (coordinate (destination s) 0) := by
    rw [x.memory, src, dst]
    rfl
  have zMemory : (secondCopy s).mem = copiedMemory 6 (firstCopy s).mem (coordinate (source s) 2)
      (coordinate (destination s) 2) := by
    rw [z.memory, srcX, dstX]
    rfl
  have frameBytes : (framed s).mem = pushedMemory s 6 := frame_saved_memory .key s
  have xBytes := (congrArg byteView xMemory).trans (memoryCopied c 0 (framed s).mem)
  have zBytes := (congrArg byteView zMemory).trans (memoryCopied c 2 (firstCopy s).mem)
  unfold prepared
  rw [set_arguments_memory]
  exact zBytes.trans (congrArg (fun memory =>
    writeCoordinate memory (coordinate (source s) 2) (coordinate (destination s) 2))
      (xBytes.trans (by rw [frameBytes, coordinate_zero, coordinate_zero])))

private theorem cursor (s : Cpu) :
    (setArguments s).regs.get .rsi = s.regs.get .rbx + 48#64 ∧
      (setArguments s).regs.get .rdi = s.regs.get .rbp + 48#64 ∧
      (setArguments s).regs.get .rsp = s.regs.get .rsp := by
  simp (config := {decide := true}) [setArguments, Regs.get_set_same, Regs.get_set_ne]

private theorem prepared_site (s : Cpu) (live : s.ms = none) :
    (prepared s).rip = s.rip + BitVec.ofNat 64 x86CallOffset := by
  rw [prepared, set_arguments_pc, (second_stage s live).pc, (first_stage s live).pc]
  change (s.rip + 20#64 + 3#64 + 4#64 + 84#64 + 4#64 + 4#64 + 84#64 + 8#64) = _
  simp only [BitVec.add_assoc]
  rfl

set_option maxRecDepth 8192 in
theorem prepare_call {base : Val} (c : Invocation base) : Prepared c := by
  let s := c.cpu
  obtain ⟨src, dst, sp, _⟩ := framed_public s
  have current := cursor (secondCopy s)
  have argSrc : (prepared s).regs.get .rsi = coordinate (source s) 1 :=
    current.1.trans (congrArg (· + 48#64) ((stage_keeps .rbx (by decide) (by decide) (by decide) s c.live).trans src))
  have argDst : (prepared s).regs.get .rdi = coordinate (destination s) 1 :=
    current.2.1.trans (congrArg (· + 48#64) ((stage_keeps .rbp (by decide) (by decide) (by decide) s c.live).trans dst))
  have stackBefore : (prepared s).regs.get .rsp = stack s - 56#64 :=
    current.2.2.trans ((stage_keeps .rsp (by decide) (by decide) (by decide) s c.live).trans sp)
  exact ⟨(prepared_site s c.live).trans (congrArg (· + BitVec.ofNat 64 x86CallOffset) c.pc),
    (set_arguments_live (secondCopy s)).trans (second_stage s c.live).live,
    stackBefore, argSrc, argDst, memory_prepared c⟩

end Crypto.BlsG1Neg.X86_64
