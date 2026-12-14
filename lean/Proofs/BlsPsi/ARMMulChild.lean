import Proofs.BlsPsi.ARMLinked
import Proofs.BlsFp6Mul.ARMWordValue
import Proofs.BlsPsi2.Layout

namespace Crypto.BlsPsi.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.BlsFp6Mul.ARM64 (packed_coefficients encoded_representation)
open Crypto.BlsFp6Mul (product_reference)
open Crypto.BlsFp2MulStandard.ARM64 (initialTerms storesOutput before_outputs compute_outputs
  exact_entry_result_exit clear_effect)
open Crypto.BlsFp2Mul.ARM64 (wordRegion readWords exitFrame restored_control epilogue
  allocated ReadWords entered restored)
open Crypto.Kzg.FrMul (pack)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside writeWords_canRead)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.Poly1305.ARM64 (run_append)

namespace Mul
export Crypto.BlsFp2MulStandard.ARM64 (Invocation code result left right stackRegion
  full_serial path_of_running public_trace)
export Crypto.BlsFp2Mul.ARM64 (values publicEntry)
end Mul

def multiplied (s : State) : State := runDecoded Mul.code s

structure MulEffect (s t : State) : Prop where
  value : BlsPsi2.readCoordinate t.mem (Mul.result s).base =
    Crypto.BlsFp6Mul.product (BlsPsi2.readCoordinate s.mem (Mul.left s).base)
      (BlsPsi2.readCoordinate s.mem (Mul.right s).base)
  ret : t.pc = s.readReg64 .lr
  live : t.status = .Running
  abi : Crypto.ARM64.Imported.ModeledCPUABI s t
  outside : ∀ p, ¬(Mul.result s).Contains p → ¬(Mul.stackRegion s).Contains p → t.mem.cells p = s.mem.cells p

private theorem mul_representation (s t : State)
    (native : Mul.values t.mem (Mul.result s).base =
      Crypto.BlsFp2Mul.reference (Crypto.BlsFp2Mul.ARM64.encoded s.mem (Mul.left s).base)
        (Crypto.BlsFp2Mul.ARM64.encoded s.mem (Mul.right s).base)) :
    BlsPsi2.readCoordinate t.mem (Mul.result s).base =
      Crypto.BlsFp6Mul.product (BlsPsi2.readCoordinate s.mem (Mul.left s).base)
        (BlsPsi2.readCoordinate s.mem (Mul.right s).base) := by
  rw [packed_coefficients,← product_reference,encoded_representation,encoded_representation] at native
  exact native

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private theorem mul_memory_frame {base : Address} (c : Mul.Invocation base) (p : Address)
    (awayResult : ¬(Mul.result c.cpu).Contains p) (awayStack : ¬(Mul.stackRegion c.cpu).Contains p) :
    (multiplied c.cpu).mem.cells p = c.cpu.mem.cells p := by
  let ready := initialTerms c.cpu
  let written := runDecoded storesOutput ready
  let cleared := runDecoded BlsFp2MulStandard.ARM64.clearStatus written
  let out := runDecoded exitFrame cleared
  have prepared := before_outputs c
  let a0 := pack (readWords c.cpu.mem (Mul.left c.cpu).base 6)
  let a1 := pack (readWords c.cpu.mem ((Mul.left c.cpu).base + 48#64) 6)
  let b0 := pack (readWords c.cpu.mem (Mul.right c.cpu).base 6)
  let b1 := pack (readWords c.cpu.mem ((Mul.right c.cpu).base + 48#64) 6)
  obtain ⟨outputs⟩ := compute_outputs ready prepared.loans a0 a1 b0 b1 prepared.first prepared.second prepared.cross
    c.leftLow c.leftHigh c.rightLow c.rightHigh
  have destination : ready.readReg64 .x2 = c.cpu.readReg64 .x2 := prepared.output
  have mem : written.mem =
      writeWords (writeWords ready.mem ((Mul.result c.cpu).base + 48#64) outputs.earlier 6)
        (Mul.result c.cpu).base outputs.later 6 := by
    simpa only [Mul.result, wordRegion, destination] using outputs.memory
  have outside (p : Address) (away : ¬(Mul.result c.cpu).Contains p) : written.mem.cells p = ready.mem.cells p := by
    have low : (wordRegion (Mul.result c.cpu).base 6).Valid := by
      have h := c.resultValid
      change (Mul.result c.cpu).base.toNat + 96 ≤ 2^64 at h
      change (Mul.result c.cpu).base.toNat + 48 ≤ 2^64
      omega
    have higher : (wordRegion ((Mul.result c.cpu).base + 48#64) 6).Valid :=
      slice_valid (Mul.result c.cpu) 48 48 c.resultValid (by change _ ≤ 96; decide) (by decide)
    rw [mem]
    exact (writeWords_outside _ _ _ _ _
      (caller_outside_delta _ low _ (fun inLow => away (by
        change (Mul.result c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (Mul.result c.cpu).base.toNat + 96
        change (Mul.result c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (Mul.result c.cpu).base.toNat + 48 at inLow
        exact ⟨inLow.1, by have := inLow.2; omega⟩)))).trans
      (writeWords_outside _ _ _ _ _ (caller_outside_delta _ higher _ (fun inHigh =>
        away (slice_inside (Mul.result c.cpu) 48 48 c.resultValid (by change _ ≤ 96; decide) (by decide) _ inHigh))))
  have sp := outputs.stack.trans prepared.stack
  have saveUnchanged (p : Address) (saved : (BlsFp2MulStandard.ARM64.savedRegion c.cpu).Contains p) :
      written.mem.cells p = (entered c.cpu).mem.cells p := by
    have notOutput : ¬(Mul.result c.cpu).Contains p := fun hit => c.stackOutput _ ⟨BlsFp2MulStandard.ARM64.saved_in_stack c p saved, hit⟩
    apply (outside p notOutput).trans
    apply prepared.prologueFrame
    intro atWork
    refine slices_disjoint (Mul.stackRegion c.cpu) 0 288 288 80 c.stackValid (by decide)
        (by change _ ≤ 384; decide) (by decide) (by decide) p ⟨?_, saved⟩
    have stack : ready.sp = allocated c.cpu := prepared.stack
    change ready.sp.toNat ≤ p.toNat ∧ p.toNat < ready.sp.toNat + 288 at atWork
    rw [stack] at atWork
    simp only [slice, Mul.stackRegion, BitVec.add_zero]
    exact atWork
  have saveReadable : ReadWords written.mem (written.sp + 288#64) 10 := by
    have h : written.sp = allocated c.cpu := sp
    rw [h]
    apply BlsFp2MulStandard.ARM64.region_read written.mem _ _ (BlsFp2MulStandard.ARM64.saved_valid c)
    intro p saved
    have orig := c.readStack p (BlsFp2MulStandard.ARM64.saved_in_stack c p saved)
    have left : written.mem.cells p = (entered c.cpu).mem.cells p := saveUnchanged p saved
    have held : (entered c.cpu).mem.canRead p 1 = true :=
      writeWords_canRead _ _ _ _ _ _ orig
    simpa only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree, Arm64.Memory.isLazyFree, Arm64.Memory.perm, left] using held
  obtain ⟨_, clearedMem, clearedSP, _, _⟩ := clear_effect written
  have clearedMem : cleared.mem = written.mem := clearedMem
  have clearedSP : cleared.sp = written.sp := clearedSP
  have exit : out = restored cleared := epilogue cleared ((clearedSP.trans sp) ▸ c.stackAlignment)
    (by rw [clearedMem, clearedSP]; exact saveReadable)
  obtain ⟨_, _, _, restMem⟩ := restored_control cleared
  have exactRun : runDecoded Mul.code c.cpu = out := by
    rw [exact_entry_result_exit, run_append, run_append, run_append]
    rfl
  have finalMem : out.mem = written.mem := (exit ▸ restMem).trans clearedMem
  change (runDecoded Mul.code c.cpu).mem.cells p = _
  rw [exactRun, finalMem, outside p awayResult]
  exact prepared.outside p awayStack

set_option maxRecDepth 18000 in
theorem mul_effect_at {base : Address} (c : Mul.Invocation base) :
    MulEffect c.cpu (multiplied c.cpu) := by
  have full := Mul.full_serial c
  have answer := full.answer
  rw [BlsFp2MulStandard.ethlib_agreement _ _
    (by simpa only [BlsFp2MulStandard.ARM64.encoded, BlsFp2MulStandard.ARM64.decode_coefficient] using c.leftLow)
    (by simpa only [BlsFp2MulStandard.ARM64.encoded, BlsFp2MulStandard.ARM64.decode_coefficient] using c.leftHigh)
    (by simpa only [BlsFp2MulStandard.ARM64.encoded, BlsFp2MulStandard.ARM64.decode_coefficient] using c.rightLow)
    (by simpa only [BlsFp2MulStandard.ARM64.encoded, BlsFp2MulStandard.ARM64.decode_coefficient] using c.rightHigh)] at answer
  exact ⟨mul_representation _ _ answer, full.returns, full.running, full.abi, mul_memory_frame c⟩

theorem mul_effect {base : Address} (c : Mul.Invocation (multiplyAt base)) :
    MulEffect c.cpu (multiplied c.cpu) := mul_effect_at c

set_option maxRecDepth 18000 in
theorem mul_paired {base : Address} (a b : Mul.Invocation (multiplyAt base))
    (same : PublicRegisters Mul.publicEntry a.cpu b.cpu) :
    ∃ events, events.length = 1180 ∧
      LinkedExecution (imageAt base) a.cpu events (multiplied a.cpu) ∧
      LinkedExecution (imageAt base) b.cpu events (multiplied b.cpu) := by
  obtain ⟨e,leftRun⟩ := Mul.path_of_running a.pc a.codeLoaded (mul_effect a).live
  obtain ⟨f,rightRun⟩ := Mul.path_of_running b.pc b.codeLoaded (mul_effect b).live
  rw [← Mul.public_trace leftRun rightRun same] at rightRun
  exact ⟨e,leftRun.event_count.trans (by decide +kernel),
    embed_multiply leftRun,embed_multiply rightRun⟩

end Crypto.BlsPsi.ARM64
