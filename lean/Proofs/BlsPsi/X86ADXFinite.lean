import Proofs.BlsPsi.X86ADXAfterAffine

namespace Crypto.BlsPsi.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

open Crypto.BlsPsi2 (atInfinity) in
def finite (s : Cpu) : Bool := !(atInfinity (Crypto.BlsPsi2.readPoint (byteView s.mem) (pointArea s).base))

open Crypto.BlsPsi2 (atInfinity scanWords scan_words_zero x86_reduce_words)
open Crypto.BlsPsi2.X86_64 (reduce)

private theorem captured_reads {base : Val} (c : Invocation base) (i : Nat) (fits : i < 12) :
    (byteView (capturedCPU c.cpu).mem).read64 (c.cpu.regs.get .rdi+192#64+BitVec.ofNat 64 (8 * i)) =
    (byteView c.cpu.mem).read64 (c.cpu.regs.get .rdi+192#64+BitVec.ofNat 64 (8 * i)) := by
  apply read64_eq_of_cells
  intro j
  apply congrArg (fun b => some (none,b))
  apply capture_outside c
  intro frame
  apply c.pointStack _ ⟨?_,frame⟩
  rw [BitVec.add_assoc,BitVec.add_assoc,← show BitVec.ofNat 64 192 = 192#64 from rfl,
    ← BitVec.ofNat_add,← BitVec.ofNat_add]
  apply caller_region_contains_offset _ c.pointValid
  have := j.isLt
  change 192 + (8 * i + j.val) < 288
  omega

private theorem captured_scan {base : Val} (c : Invocation base) (n : Nat) (fits : n ≤ 12) :
    scanWords (byteView (capturedCPU c.cpu).mem) (c.cpu.regs.get .rdi+192#64) 0#64 n =
    scanWords (byteView c.cpu.mem) (c.cpu.regs.get .rdi+192#64) 0#64 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [scanWords,scanWords,ih (by omega),captured_reads c n (by omega)]

theorem finite_scan {base : Val} (c : Invocation base) :
    (reduce (capturedCPU c.cpu) 12 != 0) = finite c.cpu := by
  have e := capture_effect c.cpu c.live
  have regs : (capturedCPU c.cpu).regs.get .rcx = c.cpu.regs.get .rdi+192#64 := e.scan
  have zero : (capturedCPU c.cpu).regs.get .rax = 0#64 := e.accu
  rw [x86_reduce_words,regs,zero,captured_scan c 12 (by decide),scan_words_zero]
  have agrees := Crypto.BlsPsi2.ARM64.zero_input (byteView c.cpu.mem) (c.cpu.regs.get .rdi)
  unfold finite
  by_cases hz : Crypto.BlsPsi2.ARM64.zeroInput (byteView c.cpu.mem) (c.cpu.regs.get .rdi+192#64) = 0#64
  · have infinity := agrees.mp hz
    change atInfinity (Crypto.BlsPsi2.readPoint (byteView c.cpu.mem) (pointArea c.cpu).base) = true at infinity
    rw [hz,infinity]
    rfl
  · have infinity : atInfinity (Crypto.BlsPsi2.readPoint (byteView c.cpu.mem) (pointArea c.cpu).base) = false := by
      apply Bool.eq_false_iff.mpr
      intro isTrue
      exact hz (agrees.mpr isTrue)
    rw [infinity]
    change ((_ != 0#64) = true)
    simpa [bne_iff_ne] using hz

end Crypto.BlsPsi.X86_64.ADX
