import Proofs.KzgVerifyCellKzgProofBatch.LinearColumns
import Proofs.KzgVerifyCellKzgProofBatch.X86CombinationReturn

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Combination
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord leaWord load_word_effect lea_word_effect)
open Crypto.Kzg.Challenge.X86_64 (move_imm_d)
open VerifyBlobKzgProofBatch.X86_64.LinearArgs (store arrange prepared)
open Blocks (Context Installed)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

variable {c : Context} {k : Linear} {s t : Cpu} {v : Input} {l : Layout} {a : Values}

open Crypto.Kzg.G1Lincomb.X86_64 (Rom Events)
open Linear (Header)
open EthLib.Cryptography.Kzg (KZGCommitment CosetEvals KZGProof)

variable {rom : Rom} {u w : Cpu} {z : Header} {log : Events}
    {cs : Array KZGCommitment} {es : Array CosetEvals} {ps : Array KZGProof}

attribute [local irreducible] args

open Crypto.BlsMillerLoop (Unchanged Stack)
open Crypto.X86_64 (byteView_write64)

def Site.protectedAt (j : Site c rom k l v a z u s) (q : Address) :=
  ¬ j.child.auth.writable q

structure Frame (j : Site c rom k l v a z u s) : Prop where
  outside : ∀ q, ¬(stack u).full.Contains q → ¬(Linear.pool l v).Contains q →
    ¬(Linear.output k l v).Contains q → j.protectedAt q
  localFrame : ∀ q, (stack u).localFrame.Contains q → j.protectedAt q

variable {j : Site c rom k l v a z u s}

theorem Setup.outside (h : Setup c k l v a u s) (ok : Ready v)
    (q : Address) (away : ¬(Linear.pool l v).Contains q) :
    (byteView (args k s).mem).cells q = (byteView s.mem).cells q := by
  rw [h.memory]
  exact (Linear.write_frame l v _ _).outside
    (Linear.pool_info h.space.valid ok).valid q away

theorem Frame.localFrame_eq (f : Frame j) (ok : Ready v) (h : Child.Run j.child log t) :
    Unchanged (byteView s.mem) (byteView t.mem) (stack u).localFrame := by
  intro q hit
  have r := j.setup.space
  have inside := Stack.local_in r.room q hit
  have away : ¬(Linear.pool l v).Contains q := fun bad =>
    r.scratch q ⟨inside,(Linear.pool_info r.valid ok).inside q bad⟩
  refine (h.outside q (f.localFrame q hit)).trans (Eq.trans ?_ (j.setup.outside ok q away))
  have valid : (stack u).returnSlot.Valid := by
    rw [← Stack.slice_link]
    exact Crypto.HMACSHA256.regionSlice_valid _ _ _ (Stack.valid r.room)
      (by change 3688 + 8 ≤ 3944; decide)
  simp only [launch,Calls.entered,(effect k s j.setup.start.live).1.1,j.setup.sp,byteView_write64]
  apply Crypto.ARM64.Imported.write64_cells_outside _ (stack u).child
  apply Crypto.ARM64.Imported.caller_outside_delta _ valid
  exact fun bad => Stack.link_local r.room q ⟨bad,hit⟩

theorem Frame.kept (f : Frame j) (r : Table.Room l v (stack u)) (h : Child.Run j.child log t)
    (q : Address) (free : ¬(stack u).full.Contains q) (away : ¬(Linear.pool l v).Contains q)
    (miss : ¬(Linear.output k l v).Contains q) :
    (byteView t.mem).cells q = (byteView s.mem).cells q := by
  have start := j.setup.outside r.ready q away
  exact (h.outside q (f.outside q free away miss)).trans ((j.setup.frame q free).trans start)

theorem Frame.column (f : Frame j) (r : Table.Room l v (stack u)) (h : Child.Run j.child log t)
    (i : Nat) (lt : i < 10) : Unchanged (byteView s.mem) (byteView t.mem) (Columns.area l v i) := by
  obtain ⟨pool,out⟩ := Linear.prior k r lt
  intro q hit
  exact f.kept r h q
    (fun bad => r.space.scratch q ⟨bad,(Columns.usable r.space.valid r.ready i (by omega)).inside q hit⟩)
    (fun bad => pool q ⟨hit,bad⟩) (fun bad => out q ⟨hit,bad⟩)

#print axioms Setup.outside
#print axioms Frame.localFrame_eq
#print axioms Frame.kept
#print axioms Frame.column
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Combination
