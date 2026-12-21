import Proofs.KzgVerifyCellKzgProofBatch.X86ResetRange

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Reset
open Blocks (Context Installed)
open Crypto.Baseline (Address)
open X86 Crypto.X86_64
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (leaWord lea_word_effect)
open private zero_rax from Proofs.KzgVerifyCellKzgProofBatch.X86KeyCompare

open Crypto.Kzg.G1Lincomb.X86_64 (Events)
open Table (Prefix)
open Accumulator (area)
open Clear (Path)

variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values}
  {s t u w : Cpu} {log : Events}

open Clear (index index_effect index_trace)
open EthLib.Cryptography.Bls (Fr)

theorem Range.index_path (r : Range c l v s log t) (g : Grants c .index t) :
    Path c t (Native.eventsFor (code .index) t) (index t) := by
  exact Clear.lift (blocks_replay .index _ r.pc r.image g)

theorem Range.zero (r : Range c l v s log t) (b : Clear.Bank l v p u t)
    (i : Nat) (hi : i < 64) :
    BatchInverse.residue (byteView (index t).mem) (Accumulator.cell l v i).base = FrInverse.encodeValue (0 : Fr) := by
  have frame := (b.room.space.unpublished (b.index_frame r.live)).2.1
  have bounds := Accumulator.location b.room hi
  refine Eq.trans (BatchInverse.scalar_same bounds.1 rfl ?_) (Accumulator.zero r.clear.zero hi)
  exact fun q hit => frame q ((Accumulator.usable b.room).inside q (bounds.2 q hit))

theorem Range.outside (r : Range c l v s log t) (b : Clear.Bank l v p u t)
    (q : Address) (free : ¬(stack u).full.Contains q) (away : ¬(area l v).Contains q) :
    (byteView (index t).mem).cells q = (byteView s.mem).cells q :=
  (b.index_frame r.live q free).trans (Accumulator.outside b.room r.clear q away)

#print axioms Range.index_path
#print axioms Range.zero
#print axioms Range.outside
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Reset
