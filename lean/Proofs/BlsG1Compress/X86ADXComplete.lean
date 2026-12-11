import Proofs.BlsG1Compress.X86ADXTail

namespace Crypto.BlsG1Compress.X86_64.ADX

local instance CompleteADXProfile : Crypto.BlsG1Affine.X86_64.FeatureProfile := ⟨true⟩

set_option maxRecDepth 20000

open X86 Crypto.Baseline
open Crypto.X86_64 (Event savedReg platformState)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.HMACSHA256 (regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.ARM64.Imported (caller_region_contains_offset)

structure SerialResult (origin out : Cpu) : Prop where
  value : (readLimbs out.mem (output origin).base).bytes = reference (point origin)
  returns : out.rip = origin.mem.readSize .q (stack origin)
  stack : Crypto.BlsG1Compress.X86_64.ADX.stack out = Crypto.BlsG1Compress.X86_64.ADX.stack origin + 8#64
  status : out.regs.get .rax = 0#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = origin.regs.get (savedReg i)
  platform : platformState out = platformState origin
  live : out.ms = none

def instructionBound : Nat := head.length + 9 + Crypto.BlsG1Affine.X86_64.instructionBound +
  Crypto.BlsFpToBytes.X86_64.ADX.stepBound + Crypto.BlsFpSignBit.X86_64.ADX.stepBound + emit.length + finish.length

private theorem events_count (ops : List Instr) (s : Cpu) : (wrapperEvents ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [wrapperEvents, List.length_cons, ih]

private theorem saved_before_emit {base : Val} (c : Invocation base) {a b s : Cpu}
    (aff : AfterAffine base c.cpu a) (bytes : AfterBytes base c.cpu a b) (sign : AfterSign base c.cpu b s)
    (p : Val) (inside : (savedArea c.cpu).Contains p) : s.mem.read p = (pushedMemory c.cpu 6).read p := by
  have beyond : ¬(Crypto.HMACSHA256.regionSlice (frame c.cpu) 0 1312).Contains p := by
    intro low
    exact regionSlices_disjoint _ 0 1312 1336 48 (frame_valid c) (by decide)
      (by change 1336 + 48 ≤ 1384; decide) p ⟨low, inside⟩
  have link : ¬(nestedLink c.cpu).Contains p := by
    intro link
    exact regionSlices_disjoint _ 1208 8 1336 48 (frame_valid c) (by decide)
      (by change 1336 + 48 ≤ 1384; decide) p ⟨link, inside⟩
  have saved := (sign.saved p inside).trans ((bytes.saved p inside).trans (aff.unchanged p beyond))
  have same := call_keeps c .affine (head_effect c).1 p link
  have before : (headEnd c.cpu).mem = pushedMemory c.cpu 6 :=
    (head_memory c.cpu c.live).trans (capture_effect c.cpu c.live).memory
  exact saved.trans (same.trans (congrArg (fun m : Mem => m.read p) before))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 7500000 in
private theorem tail {base : Val} (c : Invocation base) {a b s : Cpu} (aff : AfterAffine base c.cpu a)
    (bytes : AfterBytes base c.cpu a b) (sign : AfterSign base c.cpu b s) {events : List Event}
    (body : LinkedReplay (linked base (affineEntry c.cpu)) c.authority c.cpu events s) :
    let emitted := execute emit s
    let final := execute finish emitted
    LinkedReplay (linked base (affineEntry c.cpu)) c.authority c.cpu
      (events ++ wrapperEvents emit s ++ wrapperEvents finish emitted) final ∧ SerialResult c.cpu final := by
  let mid := execute emit s
  have mask := sign.mask.trans (bytes.mask.trans aff.mask)
  have checked := emit_effect s sign.cursor.live
  have emitRun := emit_replay c sign.cursor (body.keeps_code (c.codeRights .wrapper) (c.loaded .wrapper))
  have path := body.append emitRun
  have readyPC : mid.rip = base + BitVec.ofNat 64 140 := by
    rw [show mid.rip = _ from checked.pc, sign.cursor.pc, BitVec.add_assoc]
    rfl
  have readyStack : stack mid = stack c.cpu - 168#64 := checked.stack.trans sign.cursor.stack
  have checkedMem : mid.mem = s.mem.writeSize .b (output c.cpu).base (resultByte s) := by
    rw [show mid.mem = _ from checked.memory, sign.cursor.output]
  have outputValid : (output c.cpu).Contains (output c.cpu).base := by
    simpa only [BitVec.add_zero] using caller_region_contains_offset _ c.validOutput 0 (by decide : 0 < 48)
  have saved (p : Val) (inside : (savedArea c.cpu).Contains p) : mid.mem.read p = (pushedMemory c.cpu 6).read p := by
    rw [checkedMem]
    have apart : ¬(output c.cpu).Contains p := fun overlap => c.stackOutput p
      ⟨regionSlice_inside _ 1336 48 (frame_valid c) (by change 1336 + 48 ≤ 1384; decide) p inside, overlap⟩
    have unchanged := Crypto.X86_64.MemoryEffect.frame (.write .b (output c.cpu).base (resultByte s)) s.mem p (by
      rintro ⟨i, fit, rfl⟩
      change i < 1 at fit
      have zero : i = 0 := Nat.lt_one_iff.mp fit
      exact apart (by simpa only [zero, BitVec.add_zero] using outputValid))
    exact unchanged.trans (saved_before_emit c aff bytes sign p inside)
  have link : mid.mem.readSize .q (stack c.cpu) = c.cpu.mem.readSize .q (stack c.cpu) := by
    have readonly := keeps_readonly c path
    apply Mem.readN_congr _ _ _ 8
    intro i fits
    exact readonly.incoming _ (caller_region_contains_offset _ c.validReturn i fits)
  have regInput : mid.regs.get .rbx = (input c.cpu).base := checked.input.trans sign.cursor.input
  have regOutput : mid.regs.get .rbp = (output c.cpu).base := checked.output.trans sign.cursor.output
  have ready : ReturnReady c mid := ⟨⟨readyPC, readyStack, regInput, regOutput, checked.live⟩, link, saved⟩
  have complete := path.append (finish_replay c ready (path.keeps_code (c.codeRights .wrapper) (c.loaded .wrapper)))
  have final := return_facts c ready
  have value := emitted_encoding c sign mask
  refine ⟨complete, ⟨?_, final.pc, final.stack, final.status, final.saved, complete.keeps_platform, final.live⟩⟩
  rw [final.memory]
  exact value

set_option maxRecDepth 20000 in
set_option maxHeartbeats 7500000 in
theorem completed_pair {base : Val} (a b : Invocation base) (same : SamePublic a.cpu b.cpu) :
    ∃ outA outB events, events.length ≤ instructionBound ∧
      LinkedReplay (linked base (affineEntry a.cpu)) a.authority a.cpu events outA ∧
      LinkedReplay (linked base (affineEntry b.cpu)) b.authority b.cpu events outB ∧
      SerialResult a.cpu outA ∧ SerialResult b.cpu outB := by
  obtain ⟨preA, pathA, obsA⟩ := prefix_replay a
  obtain ⟨preB, pathB, obsB⟩ := prefix_replay b
  have prefixMatch := obsA.trans ((head_public a b same).trans obsB.symm)
  let callA := call_replay a .affine (head_effect a).1 (pathA.keeps_code (a.codeRights .wrapper) (a.loaded .wrapper))
  let callB := call_replay b .affine (head_effect b).1 (pathB.keeps_code (b.codeRights .wrapper) (b.loaded .wrapper))
  let wholeA := pathA.append callA
  let wholeB := pathB.append callB
  have fa := (head_effect a).1
  have fb := (head_effect b).1
  have matchPC := fa.pc.trans fb.pc.symm
  have matchSP : stack (headEnd a.cpu) = stack (headEnd b.cpu) := by rw [fa.stack, fb.stack, same.stack]
  have callMatch : wrapperEvents Callee.affine.arguments (headEnd a.cpu) ++ [callEvent .affine base (stack (headEnd a.cpu))] =
      wrapperEvents Callee.affine.arguments (headEnd b.cpu) ++ [callEvent .affine base (stack (headEnd b.cpu))] := by
    rw [args_public _ matchPC fa.live fb.live, matchSP]
  obtain ⟨affA, affB, mid, affineBound, rA, rB, shapeA, shapeB⟩ := affine_pair a b same wholeA wholeB
  obtain ⟨bytesA, bytesB, encoded, callEnc, bytesBound, tA, tB, codeA, codeB, countEnc⟩ := bytes_pair a b same shapeA shapeB rA rB
  obtain ⟨signA, signB, sign, callSign, signBound, qA, qB, endA, endB, countSign⟩ := sign_pair a b same shapeA shapeB codeA codeB tA tB
  have tailA := tail a shapeA codeA endA qA
  have tailB := tail b shapeB codeB endB qB
  have tailSP : stack signA = stack signB := by rw [endA.cursor.stack, endB.cursor.stack, same.stack]
  have tailPC := endA.cursor.pc.trans endB.cursor.pc.symm
  have tailOut := endA.cursor.output.trans (same.output.trans endB.cursor.output.symm)
  have flagsMatch : wrapperEvents emit signA = wrapperEvents emit signB := by
    rw [emit_events _ endA.cursor.live, emit_events _ endB.cursor.live, tailSP, tailPC, tailOut]
  have emittedA := emit_effect signA endA.cursor.live
  have emittedB := emit_effect signB endB.cursor.live
  have finishMatches : wrapperEvents finish (execute emit signA) = wrapperEvents finish (execute emit signB) :=
    finish_public (emittedA.pc.trans ((congrArg (· + 14#64) tailPC).trans emittedB.pc.symm))
      (emittedA.stack.trans (tailSP.trans emittedB.stack.symm)) emittedA.live emittedB.live
  refine ⟨_, _, _, ?_, tailA.1, ?_, tailA.2, tailB.2⟩
  · simp only [List.length_append, List.length_singleton, obsA, events_count, countEnc, countSign, instructionBound]
    change head.length + (2+1) + mid.length + 3 + encoded.length + 3 + sign.length + emit.length + finish.length ≤ _
    omega
  · rw [prefixMatch, callMatch, flagsMatch, finishMatches]
    exact tailB.1

end Crypto.BlsG1Compress.X86_64.ADX
