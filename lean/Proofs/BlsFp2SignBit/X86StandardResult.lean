import Proofs.BlsFp2SignBit.X86StandardSecond

namespace Crypto.BlsFp2SignBit.X86_64.StandardCall

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (savedBase store64_outside)
open Crypto.X86_64 (Event savedReg read64_write64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)

variable {base : Val} {c : Invocation base}

structure BeforeSelect (c : Invocation base) (s : Cpu) : Prop where
  ip : s.rip = secondLink base
  sp : stack s = (localSign c.cpu).base
  input : s.regs.get .rbp = (inputRegion c.cpu).base
  output : s.regs.get .rbx = (outputRegion c.cpu).base
  low : s.regs.get .r12 = Crypto.BlsFpSignBit.reference (readLimbs c.cpu.mem (coefficient c.cpu false).base).bytes
  high : s.mem.readSize .q (localSign c.cpu).base =
    Crypto.BlsFpSignBit.reference (readLimbs c.cpu.mem (coefficient c.cpu true).base).bytes
  live : s.ms = none

set_option maxRecDepth 15000 in
theorem second_returns {s t : Cpu} {g : ChildPoint c false (calledFirst c)} {h : ChildPoint c true (calledSecond c s)}
    (f : AfterFirst c s) (a : ComponentResult g s) (b : ComponentResult h t)
    {seenA seenB : List Event}
    (entry : LinkedReplay (family base) c.authority c.cpu seenA (calledFirst c))
    (mid : LinkedReplay (family base) c.authority c.cpu seenB (calledSecond c s)) : BeforeSelect c t := by
  have first := coefficient_preserved entry false
  have second := coefficient_preserved mid true
  have slot : stack (calledSecond c s) + 8#64 = (localSign c.cpu).base := by
    rw [h.sp, local_sign_address, BitVec.sub_eq_add_neg, BitVec.add_assoc,
      show -(64#64) + 8#64 = -(56#64) by decide +kernel]
    exact (BitVec.sub_eq_add_neg _ _).symm
  refine ⟨b.returns.trans (second_return_slot c s), b.stack.trans slot, ?_, ?_, ?_, ?_, b.live⟩
  · exact (b.saved (1 : Fin 6)).trans (second_input_pointer f)
  · exact (b.saved (0 : Fin 6)).trans (second_output_pointer f)
  · have fromFirst := (second_low_word f).trans a.word
    rw [first] at fromFirst
    exact (b.saved (2 : Fin 6)).trans fromFirst
  · have fromSecond := b.word
    rwa [second] at fromSecond

def selectedState (s : Cpu) : Cpu := execute selectSign s

structure SelectResult (c : Invocation base) (start after : Cpu) : Prop where
  ip : after.rip = base + 114#64
  sp : stack after = (localSign c.cpu).base
  live : after.ms = none
  status : after.regs.get .rax = 0#64
  word : after.mem.readSize .q (outputRegion c.cpu).base =
    reference (readLimbs c.cpu.mem (coefficient c.cpu false).base).bytes
      (readLimbs c.cpu.mem (coefficient c.cpu true).base).bytes
  exterior : ∀ p, ¬(outputRegion c.cpu).Contains p → after.mem.read p = start.mem.read p

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6500000 in
theorem select_result {s : Cpu} (ready : BeforeSelect c s)
    {prior : List Event} (run : LinkedReplay (family base) c.authority c.cpu prior s) :
    SelectResult c s (selectedState s) := by
  have shape : selectedState s = execute emitCode (scanned s) := by
    rw [selectedState, select_split, Crypto.Poly1305.X86_64.execute_append]
    rfl
  have scan := scan_effect s ready.live
  have emit := emit_effect (scanned s) scan.live
  have output := (scan.kept .rbx (by decide) (by decide)).trans ready.output
  have saved := (scan.kept .rsp (by decide) (by decide)).trans ready.sp
  have low := (scan.kept .r12 (by decide) (by decide)).trans ready.low
  have highAddress : s.regs.get .rbp + 48#64 = (coefficient c.cpu true).base := by
    rw [ready.input]
    rfl
  have high : (scanned s).regs.get .rax = (readLimbs c.cpu.mem (coefficient c.cpu true).base).orReduce := by
    rw [scan.reduced, highAddress, coefficient_preserved run true]
  have data : (selectedState s).mem = s.mem.writeSize .q (outputRegion c.cpu).base
      (reference (readLimbs c.cpu.mem (coefficient c.cpu false).base).bytes
        (readLimbs c.cpu.mem (coefficient c.cpu true).base).bytes) := by
    rw [shape, emit.memory, scan.memory, output, high, low, saved, ready.high]
    exact congrArg (s.mem.writeSize .q (outputRegion c.cpu).base)
      (select_word _ _ c.lowCanonical c.highCanonical)
  refine ⟨?_, ?_, shape ▸ emit.live, shape ▸ emit.status, ?_, ?_⟩
  · rw [shape, emit.pc, scan.pc, ready.ip, secondLink, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · change (selectedState s).regs.get .rsp = _
    rw [shape, emit.kept .rsp (by decide)]
    exact saved
  · rw [data, read64_write64]
  · intro p exterior
    rw [data]
    exact store64_outside _ _ _ _ (caller_outside_delta _ c.outputValid p exterior)

end Crypto.BlsFp2SignBit.X86_64.StandardCall
