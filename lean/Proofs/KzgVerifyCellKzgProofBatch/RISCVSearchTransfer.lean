import Proofs.KzgVerifyCellKzgProofBatch.RISCVSearchStatic
import Proofs.KzgVerifyCellKzgProofBatch.TableRanges

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64
open Entrance.Blocks (Context)
open Crypto.RISCV64 (CPU)
open EthLib.Cryptography.Kzg (KZGCommitment)
open Table (Prefix)
open Entrance (stack)
open Entrance.Rows
open Validate (after)

variable {c : Context} {l : Layout} {v : Input} {p : Prefix}
  {key : KZGCommitment} {s u t : CPU}

namespace Entrance.Search

open Crypto.ARM64.Imported (CellsOnRange canRead_cells_eq canWrite_cells_eq)
variable {k : Crypto.BlsMillerLoop.Stack} {m n : Arm64.Memory}

theorem Permissions.keep (a : Permissions l v k m) (eq : Table.Ranges l v k m n) :
    Permissions l v k n := by
  have read {w} (same : CellsOnRange n m w 8) (ok : R m w) : R n w := by
    simpa only [R,Crypto.RISCV64.Access.permitted,Crypto.RISCV64.Width.bytes,canRead_cells_eq _ _ _ _ same] using ok
  have write {w} (same : CellsOnRange n m w 8) (ok : W m w) : W n w := by
    simpa only [W,Crypto.RISCV64.Access.permitted,Crypto.RISCV64.Width.bytes,canWrite_cells_eq _ _ _ _ same] using ok
  have first : CellsOnRange n m k.body 8 := by simpa using eq.frame 0 (by decide)
  exact ⟨read first a.table,read (eq.frame 8 (by decide)) a.places,
    write (eq.frame 88 (by decide)) a.count,write (eq.frame 96 (by decide)) a.index,
    read (eq.frame 96 (by decide)) a.readIndex,read (eq.frame 88 (by decide)) a.readCount,
    fun i hi => write (eq.column 1 (by decide) i hi) (a.publish i hi),
    fun i hi j hj => read (eq.keys i hi j hj) (a.key i hi j hj),
    fun i hi => read (eq.column 0 (by decide) i hi) (a.fetch i hi),
    fun i hi => write (eq.column 0 (by decide) i hi) (a.insert i hi)⟩

theorem Permissions.update (a : Permissions l v k m) :
    Permissions l v k (Table.update l v k p key m) := by
  unfold Table.update
  apply Permissions.write
  simp only [Table.retain,Table.addPointer,SearchSlots.step]
  split
  · exact ((a.write _ _).write _ _).write _ _
  · exact a.write _ _

theorem Continue.permissions (h : Continue c l v k p key s) (a : Permissions l v k s.mem) :
    Permissions l v k (resumed p.keys key s).mem := by
  rw [h.resume.effect.2.2.1,h.toPositioned.snapshot.changes_eq]
  exact a.update

#print axioms Permissions.keep
#print axioms Permissions.update
#print axioms Continue.permissions

end Entrance.Search

namespace Commitments
open Entrance.Search (Permissions)

theorem Visit.permissions {env m test args body f} (h : Visit c l v t p s env m test args body f u)
    (a : Permissions l v (stack t) s.mem) :
    Permissions l v (stack t) (after (keyRow l v p) c (tested .commitments s) u).mem := by
  have st := h.invoke.here.test.1
  have valid := (h.invoke.here.enter h.invoke.lt h.invoke.args).1
  have changed := h.invoke.start.impact (u := u) st.bind.sp
  have before : Permissions l v (stack t) (tested .commitments s).mem := by
    rw [h.invoke.here.cursor.frame.2.1]
    exact a
  exact before.keep (changed.ranges st.table.room valid)

theorem Selected.advance (h : Selected c l v t p key s)
    (a : Permissions l v (stack t) s.mem) :
    Advance c l v t p key s := by
  have write : Entrance.Search.W s.mem (Entrance.Search.Block.addr s) := by
    rw [Entrance.Search.Block.addr,h.validated.state.bind.sp]
    exact a.index
  exact ⟨h,(h.positioned write).granted a⟩

#print axioms Visit.permissions
#print axioms Selected.advance
end Commitments

end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64
