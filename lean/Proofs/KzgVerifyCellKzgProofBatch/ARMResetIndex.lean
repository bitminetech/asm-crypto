import Proofs.KzgVerifyCellKzgProofBatch.ARMResetRange

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Reset
open Blocks (Context Installed Path)
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Crypto.Kzg.G1Lincomb.ARM64 (Events)
open Table (Prefix)
open Accumulator (area)

variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values}
  {s t u w : State} {log : Events}

open Clear (index index_effect index_trace)
open EthLib.Cryptography.Bls (Fr)

theorem Range.index_path (r : Range c l v s log t) :
    Path c t (decodedEvents (code .index) t) (index t) := by
  have live := (index_effect t).1.2.2.2.2.2.2.2.2.2.trans r.live
  exact replay .index _ r.pc r.image live

theorem Range.sum_index (r : Range c l v s log t) :
    (index t).readReg64 .x28 = (area l v).base := by
  rw [← r.sum]
  simp (config := {decide := true}) [index,Clear.code,runDecoded,execInstWithSvc,
    execMoveWide,State.writeReg,State.writeReg64,State.readReg64,State.advancePC,
    RegFile.read,RegFile.write]

theorem Range.zero (r : Range c l v s log t) (b : Clear.Bank l v p u t)
    (i : Nat) (hi : i < 64) :
    BatchInverse.residue (index t).mem (Accumulator.cell l v i).base = FrInverse.encodeValue (0 : Fr) := by
  have frame := (b.room.space.unpublished (b.index_frame)).2.1
  have bounds := Accumulator.location b.room hi
  refine Eq.trans (BatchInverse.scalar_same bounds.1 rfl ?_) (Accumulator.zero r.clear.zero hi)
  exact fun q hit => frame q ((Accumulator.usable b.room).inside q (bounds.2 q hit))

theorem Range.outside (r : Range c l v s log t) (b : Clear.Bank l v p u t)
    (q : Address) (free : ¬(stack u).full.Contains q) (away : ¬(area l v).Contains q) :
    (index t).mem.cells q = s.mem.cells q :=
  (b.index_frame q free).trans (Accumulator.outside b.room r.clear q away)

#print axioms Range.index_path
#print axioms Range.sum_index
#print axioms Range.zero
#print axioms Range.outside
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Reset
