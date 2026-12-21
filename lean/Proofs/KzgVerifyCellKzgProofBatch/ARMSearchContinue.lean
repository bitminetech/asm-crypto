import Proofs.KzgVerifyCellKzgProofBatch.TableUpdate
import Proofs.KzgVerifyCellKzgProofBatch.ARMRowBindings
import Proofs.KzgVerifyCellKzgProofBatch.ARMSearchPositioned

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Search

open Blocks (Context Installed Path)
open EthLib.Cryptography.Kzg (KZGCommitment)
open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Block (out cursor row slot)

open Table (Room Stored Prefix cell source update)
open Block (destination)
open Crypto.BlsMillerLoop (Stack)

variable {l : Layout} {v : Input} {k : Stack} {p : Prefix} {key : KZGCommitment}
  {c : Context} {s t : State}

structure Continue (c : Context) (l : Layout) (v : Input) (k : Stack)
    (p : Prefix) (key : KZGCommitment) (s : State) : Prop extends Positioned c l v k p key s where
  access : Access p.keys (reset (passed s))
  indexRead : s.mem.canRead (Block.addr s) 8 = true
  countRead : s.mem.canRead (s.sp+88#64) 8 = true

theorem Continue.initial (h : Continue c l v k p key s) :
    Initial c p.keys key (passed s) := by
  obtain ⟨sp,mem,_⟩ := h.toPositioned.frame
  refine ⟨h.toPositioned.start,?_,h.toPositioned.snapshot.contents,h.access,h.indexRead,h.countRead⟩
  rw [Block.count,sp,mem]
  exact h.table.count

theorem Continue.resume (h : Continue c l v k p key s) : Resume c p.keys key s := by
  exact ⟨⟨h.gate,h.initial⟩⟩

theorem Continue.effect (h : Continue c l v k p key s) :
    let u := resumed p.keys key s
    u.pc = c.base + BitVec.ofNat 64 (Rows.site .commitments).start ∧ Arrays.Keep s u ∧
    Table.State l v k (p.push key) u.mem ∧ row u = BitVec.ofNat 64 (p.push key).size := by
  obtain ⟨pc,keep,mem,r⟩ := h.resume.effect
  refine ⟨pc,keep,?_,?_⟩
  · rw [mem,h.toPositioned.snapshot.changes_eq]
    exact h.table.push h.lt h.bytes
  · rw [r,h.idx,(p.growth key).2.2,BitVec.ofNat_add]
    rfl

theorem Continue.paired (h : Continue c l v k p key s) (g : Continue c l v k p key t) :
    ∃ log, Path c s log (resumed p.keys key s) ∧
      Path c t log (resumed p.keys key t) ∧
      log.length ≤ 36 + 33 * p.size := by
  have pub := h.toPositioned.snapshot.public g.toPositioned.snapshot
  obtain ⟨log,a,b,n⟩ := h.resume.paired g.resume (h.stack.trans g.stack.symm) pub
  have bound := Walk.bound p.keys key
  have size := p.sizes.1
  exact ⟨log,a,b,by omega⟩

#print axioms Continue.initial
#print axioms Continue.resume
#print axioms Continue.effect
#print axioms Continue.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Search
