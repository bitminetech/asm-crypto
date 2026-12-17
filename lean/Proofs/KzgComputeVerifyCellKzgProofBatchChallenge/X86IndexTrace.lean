import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86IndexRun

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.IndexEntry

open Crypto.Baseline (Address Region CallAccess Authority AccessEvent EnvironmentAccess)
open Crypto.Poly1305.X86_64 (Replay ScheduledExecution)
open Crypto.KzgCellIndices.X86_64
open Crypto.Kzg.ComputeChallenge.X86_64 (nested restrict_event)
open Crypto.Reference.KzgCellIndices (check)
open X86
open Crypto.X86_64 (ReportedAccess)

variable {b : Buffers} {q : Request} {stack : Region} {fixed : Region → Prop}
  {base : Address} {s : Cpu}
  (a : IndexEntry b q stack fixed base s)
  (auth : Authority) (rights : Access s b stack fixed base auth)
  (env : Crypto.X86_64.Environment (ownership b stack fixed)) (tick : Nat)

include a rights in
theorem trace {serial : Cpu} {events : List Crypto.X86_64.Event}
    (path : Replay instructions base auth s (pointerCode (publicInput s)) events serial) :
    events = (base,loadCount,[⟨false,s.regs.get .rsi,8⟩]) ::
      invocationTrace (base + 3) b.cellIndices.data (s.regs.get .rsp) (indexBytes q.cellIndices) := by
  have ok (j : Nat) (h : j < 39) : canonical (base + BitVec.ofNat 64 j) = true :=
    (rights.executable j (by exact h)).1
  rw [path.observations_eq]
  unfold publicInput inputCount
  rw [pointer_observes base s a.pc a.live (ok 8 (by decide)) (ok 27 (by decide)) (ok 33 (by decide)),
    show Crypto.KzgCellIndices.inputs (s.mem.readSize .q) (s.regs.get .rdi) (loadedCount s).toNat =
      indexBytes q.cellIndices from a.decode,a.pc,a.input]

#print axioms trace
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.IndexEntry
