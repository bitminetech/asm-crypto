import Proofs.Ed25519Hash.ARM64UpdateChild
import Proofs.SHA512Blocks.MemoryEncoding

namespace Crypto.Ed25519.Hash.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFpSqrt.ARM64.Restricted (restrictMem)
open Crypto.Reference.SHA512Block (Word)
open Crypto.Reference.SHA512Final (Input finalize)
open Crypto.SHA512Update.ARM64 (readInput)
open Crypto.SHA512Final.ARM64
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay)
open Crypto.SHA512Blocks.ARM64.Caller (OrdinaryABI finalDone finalOutput)
open Crypto.SHA512Block.ARM64 (SeedRoutine finalReturning)

theorem readInput_tail (s : State) : TailLoaded s (readInput s.mem (s.readReg64 .x0)) := by
  intro i
  change _ = (Crypto.ChaCha20.readBytes s.mem (s.readReg64 .x0 + 72#64)
    ((s.mem.read64 (s.readReg64 .x0 + 64#64)).toNat % 128))[i.val].toBitVec
  simp only [Crypto.ChaCha20.readBytes, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec]

theorem readInput_chain (s : State) : ChainLoaded s (readInput s.mem (s.readReg64 .x0)) := by
  intro i
  apply Eq.symm
  apply Crypto.SHA512Blocks.state_read64
  intro j
  change _ = (Crypto.ChaCha20.readBytes s.mem (s.readReg64 .x0) 64)[j.val].toBitVec
  simp only [Crypto.ChaCha20.readBytes, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec]

private theorem returnStatus (s : State) :
    (runDecoded SeedRoutine.finalize.restore (finalReturning s)).readReg64 .x0 = 0#64 := by
  have still := Crypto.AES128CTR.ARM64.decoded_register_frame (fun r => r == 0)
    SeedRoutine.finalize.restore (finalReturning s) (by decide +kernel)
  exact (still.regs 0#5 (by decide)).trans (show (finalReturning s).readReg64 .x0 = 0#64 from rfl)

set_option maxRecDepth 12000 in
theorem transferFinalChild {base : Word} {s actual : State} {input : Input}
    (c : OutputEntry base s input) (tail : TailLoaded s input) (chain : ChainLoaded s input)
    {events} (path : LinkedReplay s events (finalDone s input.count))
    (cpu : CPUProjection s = CPUProjection actual)
    (held : SameCellsOn (scope base s).protected s.mem (restrictMem (scope base s) actual.mem)) :
    ∃ out, LinkedReplay actual events out ∧ OrdinaryABI actual out ∧
      (∀ i : Fin 64, out.mem.read8 (s.readReg64 .x1 + BitVec.ofNat 64 i.val) = ((finalize input).2.2.get i).toBitVec) ∧
      (∀ p, ¬(scope base s).exclusive p → out.mem.cells p = actual.mem.cells p) ∧
      out.readReg64 .x18 = actual.readReg64 .x18 := by
  have frame := (final_native c tail).2
  have abi : OrdinaryABI s (finalDone s input.count) :=
    ⟨frame.stack, frame.returns, frame.registers, returnStatus (finalOutput s input.count),
      frame.status.trans c.live⟩
  obtain ⟨out, run, registers, cells, physical, _⟩ := Crypto.SHA512Update.ARM64.native_restricted_schedule path
    c.permissions (quietEnvironment _) 0 actual cpu held abi
  have native := quiet_replay (run 0#32) physical.live
  refine ⟨out, native, physical, ?_, ?_,
    (projected_x18 registers).symm.trans ((Final.done_x18 s input.count).trans (projected_x18 cpu))⟩
  · intro i
    let p := s.readReg64 .x1 + BitVec.ofNat 64 i.val
    have present := caller_region_contains_offset (digestRegion s) c.digestValid i.val i.isLt
    exact (read8_of_cell p (cells p (.inr (.inl present)))).symm.trans (final_digest c tail chain i)
  · intro p outside
    apply native.frame p
    exact fun event seen write => outside ((path.borrowed_accesses c.permissions event seen).2.1 p write)

set_option maxRecDepth 12000 in
theorem finalChild {base : Word} {s actual : State} {input : Input}
    (c : OutputEntry base s input) (tail : TailLoaded s input) (chain : ChainLoaded s input)
    (cpu : CPUProjection s = CPUProjection actual)
    (held : SameCellsOn (scope base s).protected s.mem (restrictMem (scope base s) actual.mem)) :
    ∃ out events, LinkedReplay actual events out ∧ events.length ≤ 33100 ∧ OrdinaryABI actual out ∧
      (∀ i : Fin 64, out.mem.read8 (s.readReg64 .x1 + BitVec.ofNat 64 i.val) = ((finalize input).2.2.get i).toBitVec) ∧
      (∀ p, ¬(scope base s).exclusive p → out.mem.cells p = actual.mem.cells p) ∧
      out.readReg64 .x18 = actual.readReg64 .x18 := by
  obtain ⟨events, path, _, bound⟩ := public_trace c c tail tail ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨out, native, abi, digest, frame, x18⟩ := transferFinalChild c tail chain path cpu held
  exact ⟨out, events, native, bound, abi, digest, frame, x18⟩

end Crypto.Ed25519.Hash.ARM64
