import Proofs.X25519.ARM64FinishFunctional
import Proofs.X25519.ARM64OutcomeTrace

namespace Crypto.X25519.Ladder.ARM64

open Crypto.Baseline (Region)
open Crypto.Poly1305.ARM64 (Replay localInstruction)
open Crypto.Ed25519.Freeze.ARM64 (outputWords)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.X25519.Add (FieldElement)
open Crypto.X25519.Add.ARM64 (readWords)
open Crypto.X25519.Invert.ARM64 (readWords_of_cells storeWords_eq)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_outside)

structure BodyReady (base : BitVec 64) (s : Arm64.State) (scalar u : FieldElement) : Prop where
  entry : LoopStart base (decodeScalar scalar) 254 false s
  initial : Initialized u (fieldImage s.mem s.sp)
  calleeImages : InverseInputs base s
  room : 224 ≤ s.sp.toNat
  stackRead : ∀ p, (stackRegion s.sp 224).Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (stackRegion s.sp 224).Contains p → s.mem.canWrite p 1 = true
  destinationWrite : ∀ i : Fin 4,
    s.mem.canWrite (s.readReg64 .x20 + BitVec.ofNat 64 (i.val * 8)) 8 = true
  destinationOutside : ∀ j < 32,
    let p := s.readReg64 .x20 + BitVec.ofNat 64 j
    (∀ slot : Slot, 32 ≤ (p - (s.sp + BitVec.ofNat 64 slot.offset)).toNat) ∧
    64 ≤ (p - (s.sp - 64#64)).toNat ∧ ¬ (stackRegion s.sp 224).Contains p ∧
    ¬ (slotRegion s.sp .temp).Contains p

structure BodyRun (base : BitVec 64) (s out : Arm64.State) (scalar u : FieldElement) : Prop where
  path : ∃ atFinish reduced : Arm64.State, ∃ last : Bool,
    LoopRun base (decodeScalar scalar) 254 false s last atFinish ∧
    FinishRun base atFinish reduced last ∧
    Replay (image base) reduced (outputCode (decide (zeroProbe (outputWords reduced) = 0#64)))
      (outputEvents reduced) out
  loaded : (image base).CodeLoaded out.mem
  pc : out.pc = base + 692
  stack : out.sp = s.sp
  live : out.status = .Running
  cells : ∀ p : BitVec 64,
    (∀ slot : Slot, 32 ≤ (p - (s.sp + BitVec.ofNat 64 slot.offset)).toNat) →
    64 ≤ (p - (s.sp - 64#64)).toNat → ¬ (stackRegion s.sp 224).Contains p →
    ¬ (slotRegion s.sp .temp).Contains p → 32 ≤ (p - s.readReg64 .x20).toNat →
    out.mem.cells p = s.mem.cells p
  answer : (out.readReg64 .x0, (readWords out.mem (s.readReg64 .x20)).bytes) =
    let answer := referenceResult scalar u (readWords s.mem (s.readReg64 .x20)).bytes
    (BitVec.ofNat 64 answer.1.code, answer.2)

theorem output_forms (zero : Bool) : (outputCode zero).all localInstruction = true := by
  cases zero <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
theorem run_body {base : BitVec 64} {s : Arm64.State} {scalar u : FieldElement}
    (ready : BodyReady base s scalar u) : ∃ out, BodyRun base s out scalar u := by
  obtain ⟨atFinish, last, loop, work, swaps, pc, sp, bit⟩ :=
    run_ladder_loop (decodeScalar scalar) 254 (by decide) false s ready.entry
  have stack : (⟨atFinish.sp, 512⟩ : Region).Valid := by rw [sp]; exact ready.entry.stack
  have room : 224 ≤ atFinish.sp.toNat := by rw [sp]; exact ready.room
  have load : InverseInputs base atFinish := ⟨
    loop.keeps_code _ ready.calleeImages.caller, loop.keeps_code _ ready.calleeImages.callee,
    loop.keeps_code _ ready.calleeImages.exponent⟩
  have read (p) (within : (stackRegion atFinish.sp 224).Contains p) :
      atFinish.mem.canRead p 1 = true := by
    rw [sp] at within
    exact loop.keeps_read p 1 (ready.stackRead p within)
  have write (p) (within : (stackRegion atFinish.sp 224).Contains p) :
      atFinish.mem.canWrite p 1 = true := by
    rw [sp] at within
    rw [loop.keeps_write]
    exact ready.stackWrite p within
  obtain ⟨reduced, native⟩ := run_finish last pc work swaps stack room bit load read write
  obtain ⟨reducePC, reduceStack, reduceDest, reduceLive⟩ := native.state bit
  have sameDest := reduceDest.trans loop.keeps_destination
  have destination (i : Fin 4) :
      reduced.mem.canWrite (reduced.readReg64 .x20 + BitVec.ofNat 64 (i.val * 8)) 8 = true := by
    rw [sameDest, native.keeps_write bit, loop.keeps_write]
    exact ready.destinationWrite i
  have correct := native.correct (loop.decoded_refines ready.initial)
  have cells : readWords reduced.mem (s.readReg64 .x20) = readWords s.mem (s.readReg64 .x20) := by
    apply readWords_of_cells
    intro j within
    obtain ⟨fields, scratch, deep, temp⟩ := ready.destinationOutside j within
    have finish := native.cells bit (s.readReg64 .x20 + BitVec.ofNat 64 j)
      (by simpa only [sp] using fields) (by rwa [sp]) (by rwa [sp]) (by rwa [sp])
    exact finish.trans (loop.keeps_cells _ fields scratch)
  have result := output_contract reduced destination correct
  dsimp only at result
  rw [sameDest, cells] at result
  obtain ⟨finishMem, _, finishStack, finishLive, finishPC⟩ := finishOutput_effect reduced destination
  have reducedCode : (image base).CodeLoaded reduced.mem := by
    obtain ⟨_, _, affine⟩ := native.path
    exact affine.loaded
  have output := output_replay reduced reducePC reducedCode reduceLive destination
  have outputCode := replay_keeps_other_image output (output_forms _) reducedCode
  refine ⟨finishOutput reduced, ⟨⟨atFinish, reduced, last, loop, native, output⟩, outputCode, ?_,
    finishStack.trans (reduceStack.trans sp), finishLive.trans reduceLive, ?_, result⟩⟩
  · rw [finishPC, reducePC, BitVec.add_assoc]
    rfl
  · intro p fields scratch deep temp offDest
    have endCells := native.cells bit p (by simpa only [sp] using fields)
      (by rwa [sp]) (by rwa [sp]) (by rwa [sp])
    rw [finishMem]
    split
    · exact endCells.trans (loop.keeps_cells _ fields scratch)
    · rw [storeWords_eq, sameDest]
      exact (writeWords_outside _ _ _ _ _ offDest).trans (endCells.trans (loop.keeps_cells _ fields scratch))

end Crypto.X25519.Ladder.ARM64
