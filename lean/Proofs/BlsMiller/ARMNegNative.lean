import Proofs.BlsFp2NegStandard.ARMEqual
import Proofs.BlsG2Neg.ARM64Result
import Proofs.BlsG2Neg.ARM64Path

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2800000

namespace Crypto.BlsMiller.ARM64.NegNative

open Arm64 (State)
open Crypto.Poly1305 (Word)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp2Add.ARM64 (high_outside)
open Crypto.BlsFp2NegStandard.ARM64
open Crypto.BlsFpSub.ARM64 (Reads Writes)
open Crypto.BlsG2Neg.ARM64 (fp2_decodes read_written_coordinate writeCoordinate writeCoordinate_outside)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine_permitted fragment_replay)
open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved decoded_register_frame)
open Crypto.BlsFp6Neg (readFp2)

private theorem nth_inside (i : Fin 6) : i.val * 8 + 8 ≤ 48 := by
  have := i.isLt
  omega

private def laneStart (high : Bool) : Nat := if high then 48 else 0

private theorem lane_offset (high : Bool) : offset high = BitVec.ofNat 64 (laneStart high) := by
  cases high <;> rfl

private def phaseEntry (high : Bool) (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc + BitVec.ofNat 64 (phaseStart high)}

private theorem entry_pool {base : Word} (c : AmbientInvocation base) (high : Bool) :
    constantAddr high (phaseEntry high c.cpu) = (modulusRegion base).base := by
  cases high <;> simp [phaseEntry, constantAddr, phaseStart, modulusRegion, c.pc, BitVec.add_assoc]
  rfl

private theorem laneFits (high : Bool) (i : Fin 6) : laneStart high + i.val * 8 + 8 ≤ 96 := by
  have bound := nth_inside i
  cases high <;> simp [laneStart] <;> omega

private theorem operands {base : Word} (c : AmbientInvocation base) (high : Bool) :
    Operands high (phaseEntry high c.cpu) := by
  have leftRead : Reads c.cpu.mem (leftAddr c.cpu + offset high) := by
    intro i
    rw [lane_offset, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_read _ _ c.leftExtent c.readLeft _ _ (laneFits high i)
  have outWrite : Writes c.cpu.mem (resultAddr c.cpu + offset high) := by
    intro i
    rw [lane_offset, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_write _ _ c.resultExtent c.writeResult _ _ (laneFits high i)
  refine ⟨leftRead, ?_, ?_, outWrite⟩
  · rw [entry_pool]
    exact fun i => caller_region_read _ _ c.constantsExtent c.readConstants _ _ (nth_inside i)
  · rw [entry_pool]
    exact c.constantsMatch

private theorem narrow_valid {p : Word} (valid : (fieldRegion p).Valid) :
    (Region.mk p 48).Valid := by
  change p.toNat + 96 ≤ 2 ^ 64 at valid
  change p.toNat + 48 ≤ 2 ^ 64
  omega

private theorem upper {base : Word} (c : AmbientInvocation base) : SecondCoefficient c.cpu := by
  refine ⟨operands c true,
    high_outside _ _ c.resultExtent c.leftExtent (.inr c.leftDisjoint), ?_⟩
  intro i
  have addr : constantAddr false c.cpu = (modulusRegion base).base := by
    simpa [phaseEntry, phaseStart] using entry_pool c false
  rw [addr]
  apply caller_outside_delta _ (narrow_valid c.resultExtent)
  intro overlap
  have inside := caller_region_contains_offset _ c.constantsExtent i.val i.isLt
  have inDst : (fieldRegion (resultAddr c.cpu)).Contains ((modulusRegion base).base + BitVec.ofNat 64 i.val) := by
    simp only [Region.Contains, fieldRegion] at overlap ⊢
    exact ⟨overlap.1, by have hi := overlap.2; omega⟩
  exact c.constantsDisjoint _ ⟨inDst, inside⟩


structure Outcome {base : Word} (c : AmbientInvocation base) (out : State) : Prop where
  ret : out.pc = c.cpu.readReg64 .lr
  stack : out.sp = c.cpu.sp
  running : out.status = .Running
  saved : RegisterFrame nativeSaved c.cpu out
  value : (readFp2 out.mem (resultAddr c.cpu)).values =
    BlsFp2NegStandard.reference (readFp2 c.cpu.mem (leftAddr c.cpu)).bytes
  frame : ∀ p, ¬(fieldRegion (resultAddr c.cpu)).Contains p → out.mem.cells p = c.cpu.mem.cells p

theorem verified {base : Word} (c : AmbientInvocation base) :
    ∃ events, Replay (BlsFp2NegStandard.ARM64.program base) c.cpu code events (execute c.cpu) ∧
      events.length ≤ 60 ∧ Outcome c (execute c.cpu) := by
  have low : Operands false c.cpu := by
    have entry : phaseEntry false c.cpu = c.cpu := by
      simp [phaseEntry, phaseStart]
    exact entry ▸ operands c false
  obtain ⟨memory, ret, stack, running, _⟩ := serial c.cpu c.live low (upper c)
  have live := running.trans c.live
  have pc : c.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using c.pc
  obtain ⟨events, path⟩ := fragment_replay fp2_decodes pc c.code live
  have mem : (execute c.cpu).mem = writeCoordinate c.cpu.mem (resultAddr c.cpu) (answer c.cpu) := memory
  refine ⟨events, path, ?_, ⟨ret, stack, live,
    decoded_register_frame nativeSaved code c.cpu (by decide +kernel), ?_, ?_⟩⟩
  · rw [path.event_count]
    decide +kernel
  · have exactWords : readFp2 (execute c.cpu).mem (resultAddr c.cpu) = answer c.cpu := by
      rw [mem]
      exact read_written_coordinate _ _ _
    rw [exactWords]
    exact BlsFp2NegStandard.coefficients_reference _ c.leftValid
  · intro p away
    rw [mem]
    exact writeCoordinate_outside _ c.resultExtent away

#print axioms verified

end Crypto.BlsMiller.ARM64.NegNative
