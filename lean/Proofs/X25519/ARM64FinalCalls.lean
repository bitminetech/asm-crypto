import Proofs.X25519.ARM64Loop
import Proofs.X25519Invert.ARM64Native

namespace Crypto.X25519.Ladder.ARM64

open Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.X25519.Add.ARM64 (readWords)

def finalSwapSite1 : Fin 24 := 20
def finalSwapSite2 : Fin 24 := 21

theorem final_swap_invocations {base : BitVec 64} {s : Arm64.State}
    (last : Bool)
    (pc : s.pc = base + 484#64) (ready : WorkReady base s) (linked : swapCodeLoaded base s)
    (stack : (⟨s.sp, 512⟩ : Region).Valid)
    (previous : s.readReg64 .x22 = BitVec.ofNat 64 last.toNat) :
    ∃ out, SwapPairAt base finalSwapSite1 finalSwapSite2 last
      (Crypto.ChaCha20.ARM64.execute finalMask s) out ∧
      fieldImage out.mem out.sp = (fieldImage s.mem s.sp).swap last ∧ out.pc = base + 520#64 := by
  let marked := Crypto.ChaCha20.ARM64.execute finalMask s
  have effect := finalMask_effect s last previous
  have around : marked.pc = base + BitVec.ofNat 64 (prepareOffset finalSwapSite1) := by
    unfold marked
    rw [effect, pc_advance]
    change s.pc + 4 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have mem : marked.mem = s.mem := by unfold marked; rw [effect]; rfl
  have sp : marked.sp = s.sp := by unfold marked; rw [effect]; rfl
  have live : marked.status = .Running := by unfold marked; rw [effect]; exact ready.running
  have stack' : (⟨marked.sp, 512⟩ : Region).Valid := by rw [sp]; exact stack
  have linked' : swapCodeLoaded base marked := by unfold swapCodeLoaded; rw [mem]; exact linked
  have mask : marked.readReg64 .x19 = Crypto.X25519Cswap.maskWord last := by
    unfold marked
    rw [effect, reg_advance]
    rfl
  obtain ⟨out, two⟩ := invoke_swap_pair finalSwapSite1 finalSwapSite2 last rfl rfl rfl
    around (ready.same_memory mem sp live) stack' linked' mask
  refine ⟨out, two, ?_, ?_⟩
  · rw [two.points, mem, sp]
  · exact two.pc.trans (BitVec.add_assoc base 516#64 4#64)

def invertSite : Fin 24 := 22

abbrev invertBase (base : BitVec 64) := base + BitVec.ofNat 64 (routineOffset .invert)

theorem invert_plan : planAt invertSite = .inverse .temp .z2 := rfl

theorem invert_multiply_link (base : BitVec 64) :
    invertBase base + BitVec.ofNat 64 Invert.ARM64.multiplyOffset =
      base + BitVec.ofNat 64 (routineOffset .mul) := by
  unfold invertBase
  rw [BitVec.add_assoc]
  rfl

structure InverseInputs (base : BitVec 64) (s : Arm64.State) : Prop where
  caller : (Invert.ARM64.image (invertBase base)).CodeLoaded s.mem
  callee : (Invert.ARM64.Routine.multiply.image (invertBase base)).CodeLoaded s.mem
  exponent : (Invert.ARM64.exponentImage (invertBase base)).CodeLoaded s.mem

structure InvokedInverse (base : BitVec 64) (s out : Arm64.State) : Prop where
  path : ∃ ready entryEvents, Replay (image base) s (planAt invertSite).prepare entryEvents ready ∧
    Replay (image base) ready [callInstr invertSite] [instructionObservation (callInstr invertSite) ready]
      (callee invertSite ready) ∧ Invert.ARM64.LinkedReplay (invertBase base) (callee invertSite ready)
      (Invert.ARM64.boundaryEvents (callee invertSite ready)) out
  enteredPC : (swapPrepared invertSite s).pc = invertBase base
  initialRegions : Invert.ARM64.EntryRegions (swapPrepared invertSite s)
  initialImages : InverseInputs base s
  answer : Invert.RepresentsInverse (fieldImage s.mem s.sp .z2) (fieldImage out.mem out.sp .temp)
  cells : ∀ p, ¬(stackRegion s.sp 224).Contains p → ¬(slotRegion s.sp .temp).Contains p →
    out.mem.cells p = s.mem.cells p
  pc : out.pc = base + 532#64
  sp : out.sp = s.sp
  destination : out.readReg64 .x20 = s.readReg64 .x20
  live : out.status = .Running

set_option maxHeartbeats 3000000 in
theorem invoke_inverse {base : BitVec 64} {s : Arm64.State}
    (pc : s.pc = base + 520#64) (ready : WorkReady base s)
    (loaded : InverseInputs base s) (entry : Invert.ARM64.EntryRegions (swapPrepared invertSite s)) :
    ∃ out, InvokedInverse base s out := by
  let before := runDecoded (planAt invertSite).prepare s
  let entered := callee invertSite before
  obtain ⟨pre, prefixRun, arg, callPC⟩ := prepared_replay invertSite pc ready.top ready.running
  obtain ⟨_, prepSP, prepMem, prepStatus, _⟩ := (planAt invertSite).prepare_effect s
  obtain ⟨link, a0, a1, _, stack, mem, live⟩ := callee_registers invertSite before
  have start := call_replay invertSite callPC (prepMem.symm ▸ ready.top) (prepStatus.trans ready.running)
  have calleePC : entered.pc = invertBase base := by
    have reached := call_target callPC
    change entered.pc = _ at reached
    rw [invert_plan] at reached
    exact reached
  have actualSp := stack.trans prepSP
  have actualMem := mem.trans prepMem
  have started := live.trans (prepStatus.trans ready.running)
  have actualArgs : (CallPlan.inverse .temp .z2).arguments s before := by
    have asWritten : (planAt invertSite).arguments s before := arg
    rwa [invert_plan] at asWritten
  obtain ⟨targetAddr, inputAddr⟩ := actualArgs
  have output : entered.readReg64 .x1 = s.sp + BitVec.ofNat 64 Slot.temp.offset := a1.trans inputAddr
  have source : entered.readReg64 .x0 = s.sp + BitVec.ofNat 64 Slot.z2.offset := a0.trans targetAddr
  obtain ⟨out, body, effect, _⟩ := Invert.ARM64.native_inverts entered calleePC started
    (actualMem.symm ▸ loaded.caller) (actualMem.symm ▸ loaded.callee) (actualMem.symm ▸ loaded.exponent) entry
  have outSP := effect.sp.trans actualSp
  have ret : out.pc = base + 532#64 := by
    exact effect.pc.trans (link.trans ((congrArg (· + 4#64) callPC).trans (BitVec.add_assoc _ _ _)))
  have result := effect.value
  unfold Invert.ARM64.inputWords Invert.ARM64.outputWords at result
  rw [output, source, actualMem] at result
  have savedDest : out.readReg64 .x20 = entered.readReg64 .x20 :=
    effect.saved (⟨3, by decide⟩ : Fin 12)
  have keptDest : entered.readReg64 .x20 = s.readReg64 .x20 :=
    (callee_keeps invertSite before 20 (by decide)).trans ((prepare_frame invertSite s).regs 20 (by decide))
  refine ⟨out, ⟨before, pre, prefixRun, start, body⟩, calleePC, entry, loaded, ?_, ?_, ret, outSP,
    savedDest.trans keptDest, effect.live⟩
  · rw [outSP]
    change Invert.RepresentsInverse (readWords s.mem (s.sp + BitVec.ofNat 64 Slot.z2.offset)).bytes
      (readWords out.mem (s.sp + BitVec.ofNat 64 Slot.temp.offset)).bytes
    rw [Invert.RepresentsInverse, result]
    exact Invert.representative_mod _
  · intro p noStack noTarget
    have offStack : ¬(Invert.ARM64.stackRegionOf entered).Contains p := by
      unfold Invert.ARM64.stackRegionOf
      rw [actualSp]
      exact noStack
    have offTarget : ¬(Invert.ARM64.outputRegionOf entered).Contains p := by
      unfold Invert.ARM64.outputRegionOf
      rw [output]
      exact noTarget
    exact (effect.outside p offStack offTarget).trans (congrArg (fun m : Arm64.Memory => m.cells p) actualMem)

theorem InvokedInverse.keeps_x2 {base : BitVec 64} {s out : Arm64.State}
    (invoked : InvokedInverse base s out) (full : (⟨s.sp, 512⟩ : Region).Valid)
    (room : 224 ≤ s.sp.toNat) :
    fieldImage out.mem out.sp .x2 = fieldImage s.mem s.sp .x2 := by
  rw [invoked.sp]
  have each (j : Nat) (bound : j < 32) :
      out.mem.cells (s.sp + BitVec.ofNat 64 (Slot.x2.offset + j)) =
        s.mem.cells (s.sp + BitVec.ofNat 64 (Slot.x2.offset + j)) := by
    apply invoked.cells
    · intro hit
      have offsetBound : Slot.x2.offset + j < 2 ^ 64 := by change 64 + j < _; omega
      have sumBound : s.sp.toNat + (Slot.x2.offset + j) < 2 ^ 64 := by
        unfold Region.Valid at full
        change s.sp.toNat + 512 ≤ 2 ^ 64 at full
        change s.sp.toNat + (64 + j) < _
        omega
      have position : (s.sp + BitVec.ofNat 64 (Slot.x2.offset + j)).toNat =
          s.sp.toNat + (Slot.x2.offset + j) := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt offsetBound, Nat.mod_eq_of_lt sumBound]
      unfold Region.Contains stackRegion at hit
      rw [position] at hit
      have floor : (s.sp - 224#64).toNat = s.sp.toNat - 224 := by
        rw [BitVec.toNat_sub]
        change (2 ^ 64 - 224 + s.sp.toNat) % 2 ^ 64 = _
        have reorder : 2 ^ 64 - 224 + s.sp.toNat = (s.sp.toNat - 224) + 2 ^ 64 := by omega
        rw [reorder, Nat.add_mod_right, Nat.mod_eq_of_lt (by have h := s.sp.isLt; omega)]
      change _ ∧ s.sp.toNat + (Slot.x2.offset + j) < (s.sp - 224#64).toNat + 224 at hit
      rw [floor] at hit
      omega
    · exact absent_from_slot (show Slot.x2 ≠ .temp by decide) bound
  exact congrArg Crypto.X25519.Add.Words.bytes (slotWords_of_cells s.mem out.mem s.sp .x2 each)

def finalMulSite : Fin 24 := 23

theorem final_mul_plan : planAt finalMulSite = .work (.mul .d .x2 .temp) := rfl

theorem final_multiply {base : BitVec 64} {s afterInverse : Arm64.State}
    (inverse : InvokedInverse base s afterInverse) (ready : WorkReady base afterInverse)
    (full : (⟨s.sp, 512⟩ : Region).Valid) (room : 224 ≤ s.sp.toNat) :
    ∃ out, InvokedWork base finalMulSite (.mul .d .x2 .temp) afterInverse out ∧
      Invert.RepresentsInverse (fieldImage s.mem s.sp .z2) (fieldImage afterInverse.mem afterInverse.sp .temp) ∧
      Crypto.X25519.Mul.RepresentsProduct (fieldImage s.mem s.sp .x2)
        (fieldImage afterInverse.mem afterInverse.sp .temp) (fieldImage out.mem out.sp .d) := by
  let job := Work.mul .d .x2 .temp
  obtain ⟨out, ran⟩ := invoke_work finalMulSite job final_mul_plan inverse.pc ready.running ready.top
    (ready.bodies job) ready.slots ready.aligned ready.stack
  obtain ⟨_, _, _, _, _, effect, _⟩ := ran.lowered
  obtain ⟨bytes, field, memory⟩ := effect.output
  have result : fieldImage out.mem out.sp .d = bytes := by
    rw [memory]
    simp only [job, Work.target, FieldImage.store, if_true]
  refine ⟨out, ran, inverse.answer, ?_⟩
  rw [result, ← inverse.keeps_x2 full room]
  exact field

end Crypto.X25519.Ladder.ARM64
