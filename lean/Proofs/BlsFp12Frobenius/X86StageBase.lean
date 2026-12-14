import Proofs.BlsFp12Frobenius.X86NegateInputs
import Proofs.BlsFp12Frobenius.X86Multiply
import Proofs.BlsFp12Frobenius.X86AddressGrants
import Proofs.BlsFp12Frobenius.X86CopyGrants
import Proofs.BlsFp12Frobenius.X86StackGrants
import Proofs.BlsFp12Frobenius.ARMNegate

namespace Crypto.BlsFp12Frobenius.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_write64 Event)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp6Neg (fp2Region readFp2)
open Crypto.BlsFpNeg (Words negateWords)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside copiedRegion)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)

theorem local_fragment {base : Val} (c : Invocation base) {s : Cpu} (f : Fragment)
    (pc : s.rip = base + BitVec.ofNat 64 f.offset) (placed : loaded selectedInstructions base s)
    (data : DataGrants c.authority f.ops s) (live : (execute f.ops s).ms = none) :
    ∃ events, Path base c.authority s events (execute f.ops s) ∧
      Replay decodeChunk selectedInstructions base c.authority s f.ops events (execute f.ops s) ∧
      events.length = f.ops.length ∧ events = observeOps f.ops s := by
  obtain ⟨events, replay⟩ := fragment_replay (fragment_image f) pc placed (c.executeImage .wrapper) data live
  exact ⟨events, by simpa only [List.append_nil] using Path.localSegment replay (.nil _), replay, replay.event_count, replay.observed⟩

theorem call_sp {base : Val} {s : Cpu} {callee : Callee} :
    (callState s (callee.address base) (callee.resume base)).regs.get .rsp = s.regs.get .rsp - 8#64 := by
  simp [callState, Regs.get_set_same]

theorem call_link {base : Val} {s : Cpu} {callee : Callee} :
    let called := callState s (callee.address base) (callee.resume base)
    called.mem.readSize .q (called.regs.get .rsp) = callee.resume base := by
  dsimp only
  rw [call_sp]
  exact readSize_writeSize_q _ _ _

theorem call_outside {base : Val} (c : Invocation base) {s : Cpu} (callee : Callee)
    (sp : s.regs.get .rsp = scratch c.cpu) (p : Val) (outside : ¬(child c.cpu).Contains p) :
    let called := callState s (callee.address base) (callee.resume base)
    (byteView called.mem).cells p = (byteView s.mem).cells p := by
  let called := callState s (callee.address base) (callee.resume base)
  have rsp : called.regs.get .rsp = scratch c.cpu - 8#64 := call_sp.trans (congrArg (· - 8#64) sp)
  have linkEq := callee_link rsp
  have valid : (BlsFp2MulStandard.X86_64.linkRegion called).Valid := by
    rw [linkEq]
    exact slice_valid _ 312 8 (child_valid c) (by change 320 ≤ 320; decide) (by decide)
  have away : ¬(BlsFp2MulStandard.X86_64.linkRegion called).Contains p := by
    rw [linkEq]
    exact fun h => outside (slice_inside _ 312 8 (child_valid c) (by change 320 ≤ 320; decide) (by decide) _ h)
  have far := caller_outside_delta _ valid p away
  change (byteView (s.mem.writeSize .q (s.regs.get .rsp - 8#64) (callee.resume base))).cells p = _
  rw [byteView_write64]
  exact Crypto.ARM64.Imported.write64_cells_outside _ _ _ _ far

theorem write_low_outside {base : Val} (c : Invocation base) (m : Arm64.Memory) (low : Words) (p : Val)
    (away : ¬(temporary c.cpu).Contains p) :
    (writeWords m (scratch c.cpu) low).cells p = m.cells p := by
  apply writeWords_outside
  have d := caller_outside_delta _ (temporary_valid c) p away
  rw [temporary_base] at d
  exact Nat.le_trans (by decide : 48 ≤ 96) d

theorem write_high_outside {base : Val} (c : Invocation base) (m : Arm64.Memory) (high : Words) (p : Val)
    (away : ¬(temporary c.cpu).Contains p) :
    (writeWords m (scratch c.cpu + 48#64) high).cells p = m.cells p := by
  let upper := slice (temporary c.cpu) 48 48
  have valid : upper.Valid := slice_valid _ 48 48 (temporary_valid c) (by change 96 ≤ 96; decide) (by decide)
  have outside : ¬upper.Contains p := fun h => away
    (slice_inside _ 48 48 (temporary_valid c) (by change 96 ≤ 96; decide) (by decide) _ h)
  have d := caller_outside_delta _ valid p outside
  have pos : upper.base = scratch c.cpu + 48#64 := by
    change (temporary c.cpu).base + 48#64 = _
    rw [temporary_base]
  rw [pos] at d
  exact writeWords_outside _ _ _ _ _ d

private theorem copy_word_index (mem : Arm64.Memory) (p : Val) (i : Fin 6) :
    BlsFpNeg.ARM64.nthWord (readWords mem p) i.val = mem.read64 (p + BitVec.ofNat 64 (8*i.val)) := by
  fin_cases i <;> simp [BlsFpNeg.ARM64.nthWord, readWords]

theorem copy_words_exact (m : Arm64.Memory) (p q : Val) :
    Crypto.BlsFp12Conjugate.copyWords m p q 6 = writeWords m p (readWords m q) := by
  unfold Crypto.BlsFp12Conjugate.copyWords writeWords
  have folded (n : Nat) (fits : n ≤ 6) :
      Crypto.HMACSHA256.ARM64.writeWords m p (fun i => m.read64 (q + BitVec.ofNat 64 (8*i))) n =
      Crypto.HMACSHA256.ARM64.writeWords m p (BlsFpNeg.ARM64.nthWord (readWords m q)) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Crypto.HMACSHA256.ARM64.writeWords, Crypto.HMACSHA256.ARM64.writeWords, ih (by omega)]
      exact congrArg _ (copy_word_index m q ⟨n, by omega⟩).symm
  exact folded 6 (by decide)

end Crypto.BlsFp12Frobenius.X86_64
