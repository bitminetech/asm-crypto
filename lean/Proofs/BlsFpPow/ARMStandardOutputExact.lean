import Proofs.BlsFpPow.ARMStandardOutput
import Proofs.BlsFpPow.ARMPointers

namespace Crypto.BlsFpPow.ARM64.Standard

open Arm64
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords copied_outside)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)
open Crypto.BlsFpPow.ARM64 (copy48 CopyAccess read_copy outputPointers output_pointers fullStack)
open Crypto.X25519.Mul.ARM64 (movz)
open EthLib.Cryptography.Bls (Fp)

def outputResult (s : State) := runDecoded statusReturn (runDecoded copy48 (runDecoded outputPointers s))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem output_copy_exact {base : Word} (c : Invocation base) {s : State} (a : Fp)
    (entry : RoundEntry c s a 0 c.exponentWords.value)
    (wrapper : (imageAt base .wrapper).CodeLoaded s.mem)
    (product : (imageAt base .product).CodeLoaded s.mem) :
    ∃ events, LinkedExecution (imageAt base) s events (outputResult s) ∧
      (readWords (outputResult s).mem (outputArea c.cpu).base).value = powerValue a c.exponentWords.value ∧
      (∀ p, ¬(outputArea c.cpu).Contains p → (outputResult s).mem.cells p = s.mem.cells p) ∧
      (outputResult s).pc = base + 472#64 ∧ (outputResult s).sp = s.sp ∧ (outputResult s).status = .Running ∧ (outputResult s).readReg64 .x0 = 0#64 ∧
      (imageAt base .wrapper).CodeLoaded (outputResult s).mem ∧ (imageAt base .product).CodeLoaded (outputResult s).mem := by
  let ready := runDecoded outputPointers s
  let copied := runDecoded copy48 ready
  let out := runDecoded statusReturn copied
  have ptr := output_pointers s
  have work := entry.work.move ptr.memory ptr.stack
  have atOutput : s.pc = base + 436#64 := by simpa using entry.pc
  have src : pairSource ready = (slot c.cpu 0).base := by
    rw [ptr.source, slot_base, entry.work.stack]; simp
  have dst : pairTarget ready = (outputArea c.cpu).base := ptr.target.trans entry.destination
  have separate : (outputArea c.cpu).Disjoint (slot c.cpu 0) := fun p h =>
    c.stackOutput p ⟨slot_in_stack c 0 h.2, h.1⟩
  have grants : CopyAccess ready (outputArea c.cpu).base (slot c.cpu 0).base := by
    refine ⟨c.validOutput, slot_valid c 0, .inr separate, ?_, ?_⟩
    · intro k
      exact work.stackRead _ (slot_valid c 0) (fun _ => slot_in_stack c 0) _ (by change _ ≤ 48; have := k.isLt; omega)
    · intro k
      rw [work.writable]
      exact caller_region_write _ _ c.validOutput c.outputWrite _ _ (by change _ ≤ 48; have := k.isLt; omega)
  have effect := grants.effect dst src
  have readyLive : ready.status = .Running := ptr.status.trans entry.live
  have copiedLive : copied.status = .Running := effect.live.trans readyLive
  have readyPC : ready.pc = base + 444#64 := by rw [ptr.pc, atOutput]; bv_omega
  have copiedPC : copied.pc = base + 468#64 := by rw [effect.pc, readyPC]; bv_omega
  have outLive : out.status = .Running := copiedLive
  obtain ⟨early, _, setup⟩ := wrapper_fragment output_pointer_bytes atOutput wrapper readyLive
  obtain ⟨middle, _, cp⟩ := wrapper_fragment output_copy_bytes readyPC (setup.keeps_code wrapper) copiedLive
  obtain ⟨late, _, status⟩ := wrapper_fragment output_status_bytes copiedPC ((setup.append cp).keeps_code wrapper) outLive
  have whole := (setup.append cp).append status
  have mem : out.mem = copyWords s.mem (outputArea c.cpu).base (slot c.cpu 0).base 6 := by
    change copied.mem = _
    rw [effect.memory, dst, src, ptr.memory]
  have valid : (copiedRegion (outputArea c.cpu).base 6).Valid := by simpa [copiedRegion] using c.validOutput
  unfold outputResult
  refine ⟨(early ++ middle) ++ late, whole, ?_, ?_, ?_, ?_, outLive, ?_, whole.keeps_code wrapper, whole.keeps_code product⟩
  · rw [mem, read_copy]; exact entry.acc
  · intro p outside
    rw [mem]
    exact copied_outside _ _ _ _ valid p (by simpa [copiedRegion] using outside)
  · change copied.pc + 4#64 = _
    rw [copiedPC]; bv_omega
  · change copied.sp = s.sp
    exact effect.stack.trans ptr.stack
  · change (copied.writeReg64 .x0 0#64).readReg64 .x0 = _
    simp [State.readReg64, State.writeReg64, RegFile.read, RegFile.write, Reg.x0]


end Crypto.BlsFpPow.ARM64.Standard
