import Proofs.KzgVerifyCellKzgProofBatch.LinearColumns
import Proofs.KzgVerifyCellKzgProofBatch.ARMCombinationReturn

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Combination
open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open VerifyBlobKzgProofBatch.ARM64.LinearArgs (Store store arrange prepared)
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64

variable {c : Context} {k : Linear} {s t : State} {v : Input} {l : Layout} {a : Values}

open Crypto.Kzg.G1Lincomb.ARM64 (Rom Events)
open Linear (Header)
open EthLib.Cryptography.Kzg (KZGCommitment CosetEvals KZGProof)

variable {rom : Rom} {u w : State} {z : Header} {log : Events}
    {cs : Array KZGCommitment} {es : Array CosetEvals} {ps : Array KZGProof}

attribute [local irreducible] args

open Crypto.BlsMillerLoop (Unchanged Stack)

def Site.protectedAt (j : Site c rom k l v a z u s) (q : Address) :=
  ¬ j.child.rights.exclusive q

structure Frame (j : Site c rom k l v a z u s) : Prop where
  outside : ∀ q, ¬(stack u).full.Contains q → ¬(Linear.pool l v).Contains q →
    ¬(Linear.output k l v).Contains q → j.protectedAt q
  localFrame : ∀ q, (stack u).localFrame.Contains q → j.protectedAt q

variable {j : Site c rom k l v a z u s}

theorem Setup.outside (h : Setup c k l v a u s) (ok : Ready v)
    (q : Address) (away : ¬(Linear.pool l v).Contains q) :
    (args k s).mem.cells q = s.mem.cells q := by
  rw [h.memory]
  exact (Linear.write_frame l v _ _).outside
    (Linear.pool_info h.space.valid ok).valid q away

theorem Frame.localFrame_eq (f : Frame j) (ok : Ready v) (h : Child.Run j.child log t) :
    Unchanged s.mem t.mem (stack u).localFrame := by
  intro q hit
  have r := j.setup.space
  have inside := Stack.local_in r.room q hit
  have away : ¬(Linear.pool l v).Contains q := fun bad =>
    r.scratch q ⟨inside,(Linear.pool_info r.valid ok).inside q bad⟩
  exact (h.outside q (f.localFrame q hit)).trans (j.setup.outside ok q away)

theorem Frame.kept (f : Frame j) (r : Table.Room l v (stack u)) (h : Child.Run j.child log t)
    (q : Address) (free : ¬(stack u).full.Contains q) (away : ¬(Linear.pool l v).Contains q)
    (miss : ¬(Linear.output k l v).Contains q) :
    t.mem.cells q = s.mem.cells q := by
  have start := j.setup.outside r.ready q away
  exact (h.outside q (f.outside q free away miss)).trans start

theorem Frame.column (f : Frame j) (r : Table.Room l v (stack u)) (h : Child.Run j.child log t)
    (i : Nat) (lt : i < 10) : Unchanged s.mem t.mem (Columns.area l v i) := by
  obtain ⟨pool,out⟩ := Linear.prior k r lt
  intro q hit
  exact f.kept r h q
    (fun bad => r.space.scratch q ⟨bad,(Columns.usable r.space.valid r.ready i (by omega)).inside q hit⟩)
    (fun bad => pool q ⟨hit,bad⟩) (fun bad => out q ⟨hit,bad⟩)

#print axioms Setup.outside
#print axioms Frame.localFrame_eq
#print axioms Frame.kept
#print axioms Frame.column
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Combination
