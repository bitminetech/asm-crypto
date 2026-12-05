import Proofs.BlsFp12CyclotomicPow.ARMDispatch
import Proofs.BlsFp12CyclotomicPow.ARMSeedMemory
import Proofs.BlsG1Neg.ARM64CopyTrace

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 3500000

namespace Crypto.BlsFp12CyclotomicPow.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate (Word copyWords copiedRegion)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget copyPair)
open Crypto.BlsFp12Mul (element values toFp12 fromFp12)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.AES128CTR.ARM64 (preservesRegisters decoded_register_frame)

def baseValue {base : Word} (c : Invocation base) := toFp12 (element c.cpu.mem (baseRegion c.cpu).base)

structure PositiveEntry {base : Word} (c : Invocation base) (s : Arm64.State) : Prop where
  pc : s.pc = base + 244#64
  regs : LoopRegisters c s

structure PositiveSeed {base : Word} (c : Invocation base) (s : Arm64.State) : Prop where
  pc : s.pc = base + 540#64
  regs : LoopRegisters c s
  value : values s.mem (resultRegion c.cpu).base = fromFp12 (baseValue c)

theorem init_positive_split :
    initPositive = copyArgs ++ (List.replicate 36 copyPair).flatten := rfl

open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.BlsG1Neg.ARM64 (pairEventsSeries pairCode series_events WordGrants)

def positiveEvents (pc sp src dst : Word) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, []⟩, ⟨pc + 4#64, pc + 8#64, sp, sp, []⟩] ++
    pairEventsSeries 36 (pc + 8#64) sp src dst

private theorem copy_args_events (s : Arm64.State) :
    decodedEvents copyArgs s =
      [⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩, ⟨s.pc + 4#64, s.pc + 8#64, s.sp, s.sp, []⟩] := by
  simp [copyArgs, decodedEvents, instructionObservation, dataAccesses, Crypto.Poly1305.ARM64.addImm,
    Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.readReg,
    Arm64.State.writeReg, Arm64.State.advancePC, BitVec.add_assoc]

theorem seed_positive {base : Word} {c : Invocation base} {s : Arm64.State}
    (ctx : Context c s) (h : PositiveEntry c s) :
    LinkedExecution base s (positiveEvents s.pc s.sp (baseRegion c.cpu).base (resultRegion c.cpu).base)
      (runDecoded initPositive s) ∧ PositiveSeed c (runDecoded initPositive s) := by
  let args := runDecoded copyArgs s
  let final := runDecoded initPositive s
  have argsEff := copy_args s
  have src : pairSource args = (baseRegion c.cpu).base := argsEff.1.trans h.regs.src
  have dst : pairTarget args = (resultRegion c.cpu).base := argsEff.2.1.trans h.regs.dst
  have regionIn : copiedRegion (pairSource args) 72 = baseRegion c.cpu := by
    rw [src]
    rfl
  have regionOut : copiedRegion (pairTarget args) 72 = resultRegion c.cpu := by
    rw [dst]
    rfl
  have readable (i : Fin 72) : args.mem.canRead (pairSource args + BitVec.ofNat 64 (8 * (i.val : Nat))) 8 = true := by
    rw [argsEff.2.2.1, src]
    apply readable_bytes
    intro j bound
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ctx.readable _ _ (c.readBase _ (caller_region_contains_offset _ c.baseValid _ (by
      change 8 * (i.val : Nat) + j < 576
      have := i.isLt
      omega)))
  have writable (i : Fin 72) : args.mem.canWrite (pairTarget args + BitVec.ofNat 64 (8 * (i.val : Nat))) 8 = true := by
    rw [argsEff.2.2.1, dst]
    apply writable_bytes
    intro j bound
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ctx.writable _ _ (c.writeResult _ (caller_region_contains_offset _ c.resultValid _ (by
      change 8 * (i.val : Nat) + j < 576
      have := i.isLt
      omega)))
  have copy := copy_prefix args 72 (regionOut.symm ▸ c.resultValid) (regionIn.symm ▸ c.baseValid)
    (.inr (by rw [regionOut, regionIn]; exact c.resultBase)) readable writable 36 (by decide)
  have split : final = runDecoded (List.replicate 36 copyPair).flatten args := by
    rw [show final = runDecoded initPositive s from rfl, init_positive_split, run_append]
  have mem : final.mem = copyWords s.mem (resultRegion c.cpu).base (baseRegion c.cpu).base 72 := by
    rw [split, show (runDecoded (List.replicate 36 copyPair).flatten args).mem = _ from copy.memory,
      argsEff.2.2.1, dst, src]
  have buf (offset : Nat) (fits : offset + 36 ≤ 72) :
      Crypto.BlsFp6Neg.readFp6 final.mem ((resultRegion c.cpu).base + BitVec.ofNat 64 (8 * offset)) =
      Crypto.BlsFp6Neg.readFp6 s.mem ((baseRegion c.cpu).base + BitVec.ofNat 64 (8 * offset)) := by
    rw [mem]
    exact seeded_fp6 s.mem _ _ offset fits
  have equalCopy : values final.mem (resultRegion c.cpu).base = values s.mem (baseRegion c.cpu).base := by
    unfold values
    rw [show Crypto.BlsFp6Neg.readFp6 final.mem (resultRegion c.cpu).base =
      Crypto.BlsFp6Neg.readFp6 s.mem (baseRegion c.cpu).base by simpa using buf 0 (by decide)]
    rw [show Crypto.BlsFp6Neg.readFp6 final.mem ((resultRegion c.cpu).base + 288#64) =
      Crypto.BlsFp6Neg.readFp6 s.mem ((baseRegion c.cpu).base + 288#64) from buf 36 (by decide)]
  have value := equalCopy.trans (canonical_values s.mem (baseRegion c.cpu).base ctx.base_canonical)
  rw [ctx.base_value] at value
  have finalPC : final.pc = base + 540#64 := by
    rw [split, copy.pc, argsEff.2.2.2.1, h.pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have finalSP : final.sp = s.sp := by rw [split, copy.stack, argsEff.2.2.2.2.1]
  have finalLive : final.status = .Running := by
    rw [split, copy.live, argsEff.2.2.2.2.2, h.regs.live]
  have stable : SavesFrame c s final := by
    intro p hit
    rw [mem]
    have outside : ¬(copiedRegion (resultRegion c.cpu).base 72).Contains p :=
      fun dst => c.stackResult p ⟨save_inside c p hit, dst⟩
    exact Crypto.BlsFp12Conjugate.copied_outside s.mem (resultRegion c.cpu).base
      (baseRegion c.cpu).base 72 c.resultValid p outside
  let keep := fun n : Nat => n == 18 || n == 19 || n == 20 || n == 21
  have allowed : initPositive.all (preservesRegisters keep) = true := by decide +kernel
  have saved := decoded_register_frame keep initPositive s allowed
  have loop : LoopRegisters c final := {
    dst := (saved.regs 19#5 rfl).trans h.regs.dst
    src := (saved.regs 20#5 rfl).trans h.regs.src
    exp := (saved.regs 21#5 rfl).trans h.regs.exp
    stack := finalSP.trans h.regs.stack
    aligned := by rw [finalSP]; exact h.regs.aligned
    stackAligned := by unfold Arm64.State.spAligned; rw [finalSP]; exact h.regs.stackAligned
    live := finalLive
    saved := h.regs.saved.trans stable
    platform := h.regs.platform.trans (platform_of_frame keep rfl allowed)
  }
  have grant : WordGrants args.mem (pairSource args) (pairTarget args) (2*36) :=
    fun i fits => ⟨readable ⟨i, fits⟩, writable ⟨i, fits⟩⟩
  have copyCode : (List.replicate 36 copyPair).flatten = pairCode 36 := by decide +kernel
  have trace := fragment_exact (offset := 244) ctx straight_line_fragments.2.2.2.1 h.pc finalLive
  have obs : decodedEvents initPositive s =
      positiveEvents s.pc s.sp (baseRegion c.cpu).base (resultRegion c.cpu).base := by
    rw [init_positive_split, copyCode, decodedEvents_append, copy_args_events, series_events _ _ grant]
    change _ ++ pairEventsSeries 36 args.pc args.sp (pairSource args) (pairTarget args) = _
    rw [argsEff.2.2.2.1, argsEff.2.2.2.2.1, src, dst]
    rfl
  rw [obs] at trace
  exact ⟨trace, finalPC, loop, value⟩

end Crypto.BlsFp12CyclotomicPow.ARM64
