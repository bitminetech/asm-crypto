import Proofs.BlsG2Uncompress.ARMRun
import Proofs.BlsFpToBytes.ARMCall

namespace Crypto.BlsG2Uncompress.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded read8_of_cell caller_region_contains_offset)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_canRead)
open Crypto.Poly1305.ARM64 (run_append)

def headState (s : State) := runDecoded (saveArguments ++ readHeader) s

def wireHeader (s : State) := s.mem.read8 (input s).base

structure HeaderLoaded (base : Address) (s out : State) : Prop where
  pc : out.pc = base + 44#64
  stack : out.sp = s.sp - 496#64
  input : out.readReg64 .x19 = (input s).base
  output : out.readReg64 .x20 = (output s).base
  value : out.readReg64 .x21 = (wireHeader s).zeroExtend 64
  memory : out.mem = frameMem s 96#64
  live : out.status = .Running

theorem head_decodes : Checked 0 (saveArguments ++ readHeader) := by decide +kernel

private theorem read_after_save {base : Address} (c : Invocation base) (saved : State)
    (cap : Crypto.BlsG2Uncompress.ARM64.CaptureFacts c.cpu saved) :
    HeaderLoaded base c.cpu (runDecoded readHeader saved) := by
  have held : (input c.cpu).Contains (input c.cpu).base := by
    simpa using caller_region_contains_offset (input c.cpu) c.inputValid 0 (by change 0 < 96; decide)
  have readable : saved.mem.canRead (saved.readReg64 .x19) 1 = true := by
    rw [cap.memory, cap.input]
    exact writeWords_canRead _ _ _ _ _ _ (c.readInput _ held)
  have unmodified : saved.mem.read8 (saved.readReg64 .x19) = wireHeader c.cpu := by
    rw [cap.memory, cap.input]
    apply read8_of_cell
    exact saved_exterior c _ (fun frame => c.separated _ (.inr frame) (.inl held))
  rw [read_header_effect saved readable, unmodified]
  refine ⟨?_, cap.stack, ?_, ?_, ?_, cap.memory, cap.live.trans c.live⟩
  · change saved.pc + 4#64 = _
    rw [cap.pc, c.atEntry, BitVec.add_assoc]
    rfl
  · change ((saved.writeReg64 .x21 _).readReg64 .x19) = _
    have keeps (value : BitVec 64) : (saved.writeReg64 .x21 value).readReg64 .x19 = saved.readReg64 .x19 := by
      simp (config := {decide := true}) [State.writeReg64, State.readReg64, Arm64.RegFile.read, Arm64.RegFile.write]
    rw [keeps]
    exact cap.input
  · change ((saved.writeReg64 .x21 _).readReg64 .x20) = _
    have keeps (value : BitVec 64) : (saved.writeReg64 .x21 value).readReg64 .x20 = saved.readReg64 .x20 := by
      simp (config := {decide := true}) [State.writeReg64, State.readReg64, Arm64.RegFile.read, Arm64.RegFile.write]
    rw [keeps]
    exact cap.output
  · rfl

theorem head_effect {base : Address} (c : Invocation base) : HeaderLoaded base c.cpu (headState c.cpu) := by
  have aligned := Crypto.BlsFpToBytes.ARM64.stack_aligned_sub c.cpu.sp 96#64 (eq_of_beq c.alignedSP) (by decide)
  have cap := save_effect c.cpu c.alignedSP aligned (save_grants c)
  unfold headState
  rw [run_append]
  exact read_after_save c _ cap

theorem head_segment {base : Address} (c : Invocation base) :
    ∃ events, LinkedExecution (imageAt base) c.cpu events (headState c.cpu) ∧
      HeaderLoaded base c.cpu (headState c.cpu) := by
  have facts := head_effect c
  have initial : c.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using c.atEntry
  obtain ⟨events, _, linked⟩ := wrapper_segment head_decodes initial (c.loaded .wrapper) facts.live
  exact ⟨events, linked, facts⟩

#print axioms head_decodes
#print axioms head_effect
#print axioms head_segment

end Crypto.BlsG2Uncompress.ARM64
