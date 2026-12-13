import Proofs.Ed25519Verify.X86Saved
import Proofs.Ed25519Verify.ChildComposition

namespace Crypto.Ed25519.Verify.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.Ed25519.PointDecode (decodeCalls decodeCalls_value)
open Crypto.Ed25519.PointDecode.X86_64 (inputBytes)
open Crypto.Reference.Ed25519VerifyRFC (Result reference)
open Crypto.SHA512Block.X86_64 (blockObservation)
open EthLib.Base.ByteOrder (ofLE)
open Native (Replay)

def expected (c : EntryInput profile base scope root) : Result :=
  reference (inputBytes root) c.message.bytes (signatureR root) (signatureS root)

def flagWord (root : Cpu) (answer : Result) : Val :=
  match answer.valid with
  | none => root.mem.readSize .q (root.regs.get .rcx)
  | some valid => if valid then 1#64 else 0#64

structure SerialResult (root out : Cpu) (answer : Result) : Prop where
  returned : Returned root out answer.status.toBitVec
  flag : out.mem.readSize .q (root.regs.get .rcx) = flagWord root answer
  frame : PreservedOutside root.mem.read out.mem.read (flagRegion root) (frame root)

theorem EntryInput.serialFrame {profile base scope root out events} (c : EntryInput profile base scope root)
    (run : Replay scope root events out) :
    PreservedOutside root.mem.read out.mem.read (flagRegion root) (frame root) :=
  fun p flag stack => run.frame p (fun h => (c.writes p h).elim stack flag)

theorem EntryInput.rootDecodeBytes {profile base scope root} (c : EntryInput profile base scope root) :
    inputBytes (decoderChild root) = inputBytes root := by
  obtain ⟨_, path, _, _⟩ := c.prefix
  exact c.keyBytes path c.decoderDispatch.key

private theorem rejection_reference {profile base scope root} (c : EntryInput profile base scope root)
    (bad : decodeCalls (inputBytes root) = none) : expected c = ⟨5, none⟩ := by
  have h := decodeCalls_value (inputBytes root)
  rw [bad] at h
  unfold expected
  rw [reference_comparison, decode_rejected h.symm]

private theorem noncanonical_reference {profile base scope root} (c : EntryInput profile base scope root)
    {point} (good : decodeCalls (inputBytes root) = some point)
    (high : ScalarAdd.order ≤ ofLE (signatureS root)) : expected c = ⟨0, some false⟩ := by
  obtain ⟨x, y, z, t⟩ := point
  have canon := (PointDecode.decodeCalls_coordinates good).1
  have curve := canon.2.2.2.2
  have interpretation : Crypto.Reference.Ed25519VerifyRFC.decode (inputBytes root) =
      some ⟨ofLE x, ofLE y, curve⟩ := by
    unfold Crypto.Reference.Ed25519VerifyRFC.decode
    rw [PointDecode.reference_complete canon]
    simp only [Option.bind_some, Crypto.Reference.Ed25519VerifyRFC.affine, dif_pos curve]
  unfold expected
  rw [reference_comparison, interpretation]
  exact if_pos high

theorem EntryInput.invalidKeyFromDecode {profile base scope root t earlier}
    (c : EntryInput profile base scope root)
    (ran : Replay scope root earlier t) (done : DecodeResult base root (decoderChild root) t)
    (bad : decodeCalls (inputBytes root) = none) :
    ∃ later, Replay scope t later (returned (keyGate t)) ∧
      later = keyTrace base false ++ blockObservation restore (keyGate t) ∧ later.length = 12 ∧
      SerialResult root (returned (keyGate t)) (expected c) := by
  have code := done.status
  rw [c.rootDecodeBytes, bad] at code
  have nonzero : t.regs.get .rax ≠ 0#64 := by rw [code]; decide
  obtain ⟨gate, regs, live, pc, status, memory⟩ :=
    c.keyGateRun ran (c.decodedRegisters done) done.pc done.live
  simp only [ne_eq, nonzero, decide_false, if_false] at gate pc status
  have saved : KeepsSaved root (keyGate t) := (c.decodedSaved done).ofFrame (by intro j fit; rw [memory])
  obtain ⟨events, back, count, trace, returns, keep⟩ :=
    c.runReturn regs (ran.append gate) status pc live saved
  refine ⟨keyTrace base false ++ events, gate.append back, by rw [trace], ?_, ?_⟩
  · rw [List.length_append, count]
    rfl
  · rw [rejection_reference c bad]
    refine ⟨returns, ?_, c.serialFrame ((ran.append gate).append back)⟩
    rw [keep, memory, c.decodedFlag done]
    rfl

theorem EntryInput.noncanonicalFromDecode {profile base scope root t earlier}
    (c : EntryInput profile base scope root)
    (ran : Replay scope root earlier t) (done : DecodeResult base root (decoderChild root) t)
    {point} (good : decodeCalls (inputBytes root) = some point)
    (high : ScalarAdd.order ≤ ofLE (signatureS root)) :
    ∃ later, Replay scope t later (returned (zeroExit (scalarGate (keyGate t)))) ∧
      later = keyTrace base true ++ blockObservation scalarGateCode (keyGate t) ++
        zeroTrace base (root.regs.get .rcx) ++ blockObservation restore (zeroExit (scalarGate (keyGate t))) ∧
      SerialResult root (returned (zeroExit (scalarGate (keyGate t)))) (expected c) := by
  have status0 : t.regs.get .rax = 0#64 := by
    rw [done.status, c.rootDecodeBytes, good]
    rfl
  obtain ⟨gate, regs, live, pc, _, memory⟩ :=
    c.keyGateRun ran (c.decodedRegisters done) done.pc done.live
  simp only [status0, decide_true, if_true] at gate pc
  obtain ⟨scalar, gRegs, gLive, gPC, gMemory⟩ := c.scalarGateRun (ran.append gate) regs pc live
  rw [if_neg (Nat.not_lt.mpr high)] at gPC
  obtain ⟨zero, zRegs, zPC, zStatus, zLive, zMemory⟩ :=
    c.zeroFlagRun ((ran.append gate).append scalar) gRegs gPC gLive
  have saved : KeepsSaved root (scalarGate (keyGate t)) :=
    (c.decodedSaved done).ofFrame (by intro j fit; rw [gMemory, memory])
  obtain ⟨events, back, _, trace, returns, keep⟩ :=
    c.runReturn zRegs (((ran.append gate).append scalar).append zero) zStatus zPC zLive (c.zeroSaved saved zMemory)
  have program := ((gate.append scalar).append zero).append back
  refine ⟨_, program, by rw [trace], ?_⟩
  rw [noncanonical_reference c good high]
  refine ⟨returns, ?_, c.serialFrame (ran.append program)⟩
  rw [keep, zMemory, readSize_writeSize_q]
  rfl

#print axioms EntryInput.invalidKeyFromDecode
#print axioms EntryInput.noncanonicalFromDecode

end Crypto.Ed25519.Verify.X86_64
