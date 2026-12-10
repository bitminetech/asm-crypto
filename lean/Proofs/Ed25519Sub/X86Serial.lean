import Proofs.Ed25519Sub.X86Arithmetic
import Proofs.X25519Add.FieldLayout
import Proofs.X86_64.Memory64
import Proofs.HMACSHA256.ARM64Memory

namespace Crypto.Ed25519.Sub.X86_64

open X86
open Crypto.X25519.Add (Words Words.bytes ofLE_words mask38)
open Crypto.X25519.Add.X86_64
  (resultWords memoryWords)
open Crypto.Curve25519Sub (subLastBorrow38 subBorrow38 subLimbs final_arithmetic)
open Crypto.Reference.Curve25519Sub (RepresentsDifference foldedDifference_reference)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (saveWord step_mov)
open Crypto.X86_64 (byteView byteView_write64)

def core : List Instr :=
  loads ++ difference ++ [captureCarry, restrictCarry] ++ foldWords ++
    [captureCarry, restrictCarry, foldLow] ++ stores

def body : List Instr := core ++ [status]

private theorem execute_append (front back : List Instr) (s : Cpu) :
    execute (front ++ back) s = execute back (execute front s) := by
  simp [execute, List.foldl_append]

def storeWords (m : Arm64.Memory) (p : Val) (w : Words) : Arm64.Memory :=
  (((m.write64 p w.low).write64 (p + 8) w.midLow).write64 (p + 16) w.midHigh).write64 (p + 24) w.high

private theorem serial_reference (a b : Words) :
    RepresentsDifference a.bytes b.bytes
      (subLastBorrow38 (subBorrow38 (subLimbs a b))).bytes := by
  have agrees := (foldedDifference_reference a.bytes b.bytes).2
  rw [RepresentsDifference, ofLE_words, final_arithmetic, ← ofLE_words a, ← ofLE_words b]
  exact agrees

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem stores_effect (s : Cpu) (live : s.ms = none) :
    let out := execute stores s
    byteView out.mem = storeWords (byteView s.mem) (s.regs.get .rdx) (resultWords s) ∧
      out.regs = s.regs ∧ out.ms = none ∧ out.rip = s.rip + 15#64 := by
  simp (config := {decide := true}) [stores, execute, saveWord, step_mov, live,
    Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setRip, Ea.addr, Ea.offset,
    Crypto.ChaCha20.X86_64.fromReg, BitVec.add_assoc, storeWords, resultWords, byteView_write64]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem core_serial (s : Cpu) (live : s.ms = none) :
    let a := memoryWords s (s.regs.get .rdi)
    let b := memoryWords s (s.regs.get .rsi)
    let result := subLastBorrow38 (subBorrow38 (subLimbs a b))
    let out := execute core s
    byteView out.mem = storeWords (byteView s.mem) (s.regs.get .rdx) result ∧
      out.ms = none ∧ RepresentsDifference a.bytes b.bytes result.bytes := by
  let beforeSum := execute loads s
  let afterSum := execute difference beforeSum
  let ready := execute [captureCarry, restrictCarry] afterSum
  let folded := execute foldWords ready
  let last := execute [captureCarry, restrictCarry] folded
  let reduced := execute [foldLow] last
  obtain ⟨a, srcB, dest1, mem1, live1, _⟩ := read_loads s live
  obtain ⟨summed, dest2, mem2, live2, _⟩ := difference_effect beforeSum live1
  obtain ⟨carry1, dest3, keep8, keep9, keep10, keep11, mem3, live3, _⟩ := capture_mask afterSum live2
  have carryReady : ready.regs.get .rax = mask38 afterSum.flags.cf := carry1
  obtain ⟨first, dest4, mem4, live4, _⟩ := fold_effect ready live3 afterSum.flags.cf carryReady
  obtain ⟨carry2, dest5, kept8, kept9, kept10, kept11, mem5, live5, _⟩ := capture_mask folded live4
  have carryLast : last.regs.get .rax = mask38 folded.flags.cf := carry2
  obtain ⟨second, dest6, mem6, live6, _⟩ := last_fold_effect last live5 folded.flags.cf carryLast
  obtain ⟨stored, _, live7, _⟩ := stores_effect reduced live6
  change ready.regs.get .r8 = afterSum.regs.get .r8 at keep8
  change ready.regs.get .r9 = afterSum.regs.get .r9 at keep9
  change ready.regs.get .r10 = afterSum.regs.get .r10 at keep10
  change ready.regs.get .r11 = afterSum.regs.get .r11 at keep11
  have preservedWords1 : resultWords ready = resultWords afterSum := by
    simp only [resultWords, keep8, keep9, keep10, keep11]
  change last.regs.get .r8 = folded.regs.get .r8 at kept8
  change last.regs.get .r9 = folded.regs.get .r9 at kept9
  change last.regs.get .r10 = folded.regs.get .r10 at kept10
  change last.regs.get .r11 = folded.regs.get .r11 at kept11
  have preservedWords2 : resultWords last = resultWords folded := by
    simp only [resultWords, kept8, kept9, kept10, kept11]
  change beforeSum.regs.get .rsi = s.regs.get .rsi at srcB
  change beforeSum.mem = s.mem at mem1
  change resultWords beforeSum = memoryWords s (s.regs.get .rdi) at a
  have b : memoryWords beforeSum (beforeSum.regs.get .rsi) = memoryWords s (s.regs.get .rsi) := by
    simp only [memoryWords, srcB, mem1]
  change (resultWords afterSum, afterSum.flags.cf) =
    subLimbs (resultWords beforeSum) (memoryWords beforeSum (beforeSum.regs.get .rsi)) at summed
  have intermediate : (resultWords folded, folded.flags.cf) =
      subBorrow38 (subLimbs (memoryWords s (s.regs.get .rdi)) (memoryWords s (s.regs.get .rsi))) := by
    simpa only [preservedWords1, summed, a, b] using first
  have final := second.trans (congrArg subLastBorrow38
    ((show (resultWords last, folded.flags.cf) = (resultWords folded, folded.flags.cf) from by rw [preservedWords2]).trans intermediate))
  simp only [core, List.append_assoc, execute_append]
  change byteView (execute stores reduced).mem = _ ∧ _ ∧ _
  refine ⟨?_, live7, serial_reference _ _⟩
  rw [stored, mem6, mem5, mem4, mem3, mem2, mem1, dest6, dest5, dest4, dest3, dest2, dest1, final]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem status_effect (s : Cpu) (live : s.ms = none) :
    let out := execute [status] s
    out.regs.get .rax = 0 ∧ out.mem = s.mem ∧ out.ms = none := by
  simp only [execute, List.foldl_cons, List.foldl_nil, status]
  rw [step_xor_reg_reg .d .rax .rax live]
  simp [Cpu.getReg, Value.writeView, Regs.get_set_same, live]
  decide +kernel

set_option maxRecDepth 8192 in
theorem body_serial (s : Cpu) (live : s.ms = none) :
    let a := memoryWords s (s.regs.get .rdi)
    let b := memoryWords s (s.regs.get .rsi)
    let result := subLastBorrow38 (subBorrow38 (subLimbs a b))
    let out := execute body s
    byteView out.mem = storeWords (byteView s.mem) (s.regs.get .rdx) result ∧
      out.ms = none ∧ out.regs.get .rax = 0 ∧ RepresentsDifference a.bytes b.bytes result.bytes := by
  have coreResult := core_serial s live
  have statusResult := status_effect (execute core s) coreResult.2.1
  simp only [body, execute_append]
  exact ⟨(congrArg byteView statusResult.2.1).trans coreResult.1, statusResult.2.2,
    statusResult.1, coreResult.2.2⟩

end Crypto.Ed25519.Sub.X86_64
