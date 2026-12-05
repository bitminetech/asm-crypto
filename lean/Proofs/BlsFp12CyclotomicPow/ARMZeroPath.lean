import Proofs.BlsFp12CyclotomicPow.ARMReturn
import Proofs.BlsFp12CyclotomicPow.ARMZeroSeedMemory
import Proofs.BlsFp12CyclotomicPow.ARMZeroTrace
import Proofs.BlsG1Neg.ARM64CopyTrace

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000

namespace Crypto.BlsFp12CyclotomicPow.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate (Word copyWords copiedRegion)
open Crypto.BlsFp12Conjugate.ARM64 (copyPair pairSource pairTarget)
open Crypto.BlsFp12Mul (values fromFp12)
open Crypto.HMACSHA256.ARM64 (writeWords_canWrite writeWords_outside)
open Crypto.Poly1305.ARM64 (run_append addImm)
open Crypto.AES128CTR.ARM64 (preservesRegisters decoded_register_frame)
open EthLib.Cryptography.Bls (Fp12)

def placeZeros : Arm64.Instr := addImm .x12 .x19 48

theorem init_zero_split :
    initZero = zeroSource ++ (List.replicate 3 copyPair).flatten ++ [placeZeros] ++ List.replicate 33 zeroPair := by
  rfl

theorem zero_position (s : Arm64.State) :
    runDecoded [placeZeros] s = (s.writeReg64 .x12 (s.readReg64 .x19 + 48#64)).advancePC := by
  simp (config := {decide := true}) [placeZeros, addImm, runDecoded,
    Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add,
    Arm64.State.readReg, Arm64.State.writeReg]

open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.BlsG1Neg.ARM64 (pairEventsSeries pairCode series_events WordGrants)

def zeroEvents (pc sp dst one : Word) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, []⟩,
   ⟨pc + 4#64, pc + 8#64, sp, sp, []⟩,
   ⟨pc + 8#64, pc + 12#64, sp, sp, []⟩] ++
  pairEventsSeries 3 (pc + 12#64) sp one dst ++
  [⟨pc + 36#64, pc + 40#64, sp, sp, []⟩] ++
  writeZeroEvents 33 (pc + 40#64) sp (dst + 48#64)

private theorem source_events (s : Arm64.State) :
    decodedEvents zeroSource s =
      [⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩,
       ⟨s.pc + 4#64, s.pc + 8#64, s.sp, s.sp, []⟩,
       ⟨s.pc + 8#64, s.pc + 12#64, s.sp, s.sp, []⟩] := by
  simp [zeroSource, decodedEvents, instructionObservation, dataAccesses, addImm,
    Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.readReg,
    Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC, BitVec.add_assoc]

private theorem position_events (s : Arm64.State) :
    decodedEvents [placeZeros] s = [⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩] := by
  change [(⟨s.pc, (runDecoded [placeZeros] s).pc, s.sp, (runDecoded [placeZeros] s).sp, []⟩ :
    InstructionObservation)] = _
  rw [zero_position]
  rfl

theorem seed_zero {base : Word} {c : Invocation base} {s : Arm64.State}
    (ctx : Context c s) (regs : LoopRegisters c s) (pc : s.pc = base + 44#64) :
    LinkedExecution base s (zeroEvents s.pc s.sp (resultRegion c.cpu).base (constantRegion base .one).base)
      (runDecoded initZero s) ∧
      (runDecoded initZero s).pc = base + 216#64 ∧ LoopRegisters c (runDecoded initZero s) ∧
      values (runDecoded initZero s).mem (resultRegion c.cpu).base = fromFp12 (1 : Fp12) := by
  let one := constantRegion base .one
  let args := runDecoded zeroSource s
  let oneState := runDecoded (List.replicate 3 copyPair).flatten args
  let zeroState := runDecoded [placeZeros] oneState
  let out := runDecoded initZero s
  let trailing := BlsFp12Conjugate.slice (resultRegion c.cpu) 48 528
  have effect := one_args s
  have src : pairSource args = one.base := by
    rw [effect.1, pc, BitVec.add_assoc]
    rfl
  have dst : pairTarget args = (resultRegion c.cpu).base := effect.2.1.trans regs.dst
  have srcRegion : copiedRegion (pairSource args) 6 = one := by rw [src]; rfl
  have dstRegion : copiedRegion (pairTarget args) 6 =
      BlsFp12Conjugate.slice (resultRegion c.cpu) 0 48 := by
    rw [dst]
    simp [copiedRegion, BlsFp12Conjugate.slice]
  have srcBytes : (copiedRegion (pairSource args) 6).Valid := srcRegion.symm ▸ c.constantsValid .one
  have dstBytes : (copiedRegion (pairTarget args) 6).Valid := by
    rw [dstRegion]
    exact BlsFp12Conjugate.slice_valid _ 0 48 c.resultValid (by change _ ≤ 576; decide) (by decide)
  have apart : (copiedRegion (pairTarget args) 6).Disjoint (copiedRegion (pairSource args) 6) := by
    intro p both
    exact c.resultConstants .one p ⟨BlsFp12Conjugate.slice_inside _ 0 48 c.resultValid
      (by change _ ≤ 576; decide) (by decide) p (dstRegion ▸ both.1),
      (show one.Contains p from srcRegion ▸ both.2)⟩
  have read (i : Fin 6) : args.mem.canRead (pairSource args + BitVec.ofNat 64 (8 * (i.val : Nat))) 8 = true := by
    rw [effect.2.2.1, src]
    apply readable_bytes
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ctx.readable _ _ (c.readConstants .one _
      (caller_region_contains_offset _ (c.constantsValid .one) _ (by change _ < 48; have := i.isLt; omega)))
  have initialWrite (i : Nat) (bound : i < 72) :
      s.mem.canWrite ((resultRegion c.cpu).base + BitVec.ofNat 64 (8 * i)) 8 = true := by
    apply writable_bytes
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ctx.writable _ _ (c.writeResult _
      (caller_region_contains_offset _ c.resultValid _ (by change _ < 576; omega)))
  have wr (i : Fin 6) : args.mem.canWrite (pairTarget args + BitVec.ofNat 64 (8 * (i.val : Nat))) 8 = true := by
    rw [effect.2.2.1, dst]
    exact initialWrite i.val (by have := i.isLt; omega)
  have copied := copy_prefix args 6 dstBytes srcBytes (Or.inr apart) read wr 3 (by decide)
  have copiedMem : oneState.mem = copyWords s.mem (resultRegion c.cpu).base one.base 6 := by
    rw [show oneState.mem = _ from copied.memory, src, dst, effect.2.2.1]
  have argsKeep : args.readReg64 .x19 = s.readReg64 .x19 :=
    (decoded_register_frame (fun r => r == 19) zeroSource s (by decide +kernel)).regs 19#5 rfl
  have zeroStateMem : zeroState.mem = oneState.mem := by
    change (runDecoded [placeZeros] oneState).mem = _
    rw [zero_position]
    rfl
  have zeroPointer : pairTarget zeroState = trailing.base := by
    change pairTarget (runDecoded [placeZeros] oneState) = _
    rw [zero_position]
    change oneState.readReg64 .x19 + 48#64 = _
    rw [show oneState.readReg64 .x19 = _ from copied.dstSaved, argsKeep, regs.dst]
    rfl
  have regionWrite (i : Fin (2*33)) : zeroState.mem.canWrite (pairTarget zeroState + BitVec.ofNat 64 (8 * (i.val : Nat))) 8 = true := by
    rw [zeroStateMem, copiedMem]
    unfold copyWords
    rw [writeWords_canWrite, zeroPointer]
    change s.mem.canWrite ((resultRegion c.cpu).base + 48#64 + BitVec.ofNat 64 (8 * (i.val : Nat))) 8 = true
    have geom : (resultRegion c.cpu).base + 48#64 + BitVec.ofNat 64 (8 * (i.val : Nat)) =
        (resultRegion c.cpu).base + BitVec.ofNat 64 (8*(6 + i.val)) := by
      rw [BitVec.add_assoc, ← show BitVec.ofNat 64 48 = 48#64 by rfl, ← BitVec.ofNat_add]
      congr 2
      omega
    rw [geom]
    exact initialWrite (6 + i.val) (by have := i.isLt; omega)
  have zeroes := zero_prefix zeroState 33 regionWrite
  have outSplit : out = runDecoded (List.replicate 33 zeroPair) zeroState := by
    change runDecoded initZero s = _
    rw [init_zero_split, run_append, run_append, run_append]
  have outMemory : out.mem = initializeOne s.mem (resultRegion c.cpu).base one.base := by
    rw [outSplit, zeroes.memory, zeroStateMem, copiedMem, zeroPointer]
    rfl
  have outPc : out.pc = base + 216#64 := by
    rw [outSplit, zeroes.pc]
    have zPc : zeroState.pc = oneState.pc + 4#64 := by
      change (runDecoded [placeZeros] oneState).pc = _
      rw [zero_position]
      rfl
    rw [zPc, show oneState.pc = _ from copied.pc, effect.2.2.2.1, pc]
    simp only [BitVec.add_assoc]
    rfl
  have outSp : out.sp = s.sp := by
    rw [outSplit, zeroes.stack]
    change (runDecoded [placeZeros] oneState).sp = _
    rw [zero_position]
    exact copied.stack.trans effect.2.2.2.2.1
  have live : out.status = .Running := by
    rw [outSplit, zeroes.live]
    change (runDecoded [placeZeros] oneState).status = _
    rw [zero_position]
    exact copied.live.trans (effect.2.2.2.2.2.trans regs.live)
  let keep := fun r : Nat => r == 18 || r == 19 || r == 20 || r == 21
  have saved := decoded_register_frame keep initZero s (by decide +kernel)
  have frame : SavesFrame c s out := by
    intro p onFrame
    have awayResult : ¬(resultRegion c.cpu).Contains p :=
      fun hit => c.stackResult p ⟨save_inside c p onFrame, hit⟩
    have tailValid : trailing.Valid :=
      BlsFp12Conjugate.slice_valid _ 48 528 c.resultValid (by change _ ≤ 576; decide) (by decide)
    have noTail : ¬trailing.Contains p :=
      fun hit => awayResult (BlsFp12Conjugate.slice_inside _ 48 528 c.resultValid (by change _ ≤ 576; decide) (by decide) p hit)
    have firstValid : (copiedRegion (resultRegion c.cpu).base 6).Valid := dst ▸ dstBytes
    have noFirst : ¬(copiedRegion (resultRegion c.cpu).base 6).Contains p := by
      intro hit
      apply awayResult
      change (resultRegion c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (resultRegion c.cpu).base.toNat + 48 at hit
      exact ⟨hit.1, by have := hit.2; change _ < (resultRegion c.cpu).base.toNat + 576; omega⟩
    rw [outMemory, initializeOne]
    rw [writeWords_outside _ _ _ _ _ (caller_outside_delta _ tailValid _ noTail)]
    exact BlsFp12Conjugate.copied_outside _ _ _ _ firstValid p noFirst
  have ready : LoopRegisters c out :=
    ⟨(saved.regs 19#5 rfl).trans regs.dst, (saved.regs 20#5 rfl).trans regs.src,
      (saved.regs 21#5 rfl).trans regs.exp, outSp.trans regs.stack,
      by rw [outSp]; exact regs.aligned,
      by unfold Arm64.State.spAligned; rw [outSp]; exact regs.stackAligned, live, regs.saved.trans frame,
      regs.platform.trans (platform_of_frame keep rfl (by decide +kernel))⟩
  have seed : values out.mem (resultRegion c.cpu).base = fromFp12 (1 : Fp12) := by
    rw [outMemory]
    exact initialized_value s.mem c.resultValid
      ((congrArg Crypto.Kzg.FrMul.pack (constant_words ctx .one 6 (by change _ ≤ 48; decide))).trans c.oneValue)
  have grant : WordGrants args.mem (pairSource args) (pairTarget args) (2*3) :=
    fun i fits => ⟨read ⟨i, fits⟩, wr ⟨i, fits⟩⟩
  have code : (List.replicate 3 copyPair).flatten = pairCode 3 := by decide +kernel
  have copyTrace : decodedEvents (List.replicate 3 copyPair).flatten args =
      pairEventsSeries 3 (s.pc + 12#64) s.sp one.base (resultRegion c.cpu).base := by
    rw [code, series_events _ _ grant]
    change pairEventsSeries 3 args.pc args.sp (pairSource args) (pairTarget args) = _
    rw [effect.2.2.2.1, effect.2.2.2.2.1, src, dst]
  have copyPC : oneState.pc = s.pc + 36#64 := by
    rw [show oneState.pc = _ from copied.pc, effect.2.2.2.1, BitVec.add_assoc]
    rfl
  have copySP : oneState.sp = s.sp := copied.stack.trans effect.2.2.2.2.1
  have zeroPC : zeroState.pc = s.pc + 40#64 := by
    change (runDecoded [placeZeros] oneState).pc = _
    rw [zero_position]
    change oneState.pc + 4#64 = _
    rw [copyPC, BitVec.add_assoc]
    rfl
  have zeroSP : zeroState.sp = s.sp := by
    change (runDecoded [placeZeros] oneState).sp = _
    rw [zero_position]
    exact copySP
  have seen : decodedEvents initZero s =
      zeroEvents s.pc s.sp (resultRegion c.cpu).base (constantRegion base .one).base := by
    rw [init_zero_split, decodedEvents_append, decodedEvents_append, decodedEvents_append, source_events]
    change _ ++ decodedEvents (List.replicate 3 copyPair).flatten args ++ decodedEvents [placeZeros] oneState ++
      decodedEvents (List.replicate 33 zeroPair) zeroState = _
    rw [copyTrace, position_events, copyPC, copySP, zero_prefix_trace _ _ regionWrite, zeroPC, zeroSP,
      zeroPointer, BitVec.add_assoc]
    rfl
  have path := fragment_exact (offset := 44) ctx straight_line_fragments.2.1 pc live
  exact ⟨seen ▸ path, outPc, ready, seed⟩

end Crypto.BlsFp12CyclotomicPow.ARM64
