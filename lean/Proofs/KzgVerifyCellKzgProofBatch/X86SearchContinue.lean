import Proofs.KzgVerifyCellKzgProofBatch.TableUpdate
import Proofs.KzgVerifyCellKzgProofBatch.X86RowBindings
import Proofs.KzgVerifyCellKzgProofBatch.X86SearchPositioned

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search

open Blocks (Context Installed)
open EthLib.Cryptography.Kzg (KZGCommitment)
open X86
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64 (byteView)
open Block (out cursor row slot)

open Crypto.X86_64 (byteView_read64 byteView_write64)
open Table (Room Stored Prefix cell source update)
open Block (destination)
open Crypto.BlsMillerLoop (Stack)

variable {l : Layout} {v : Input} {k : Stack} {p : Prefix} {key : KZGCommitment}
  {c : Context} {s t : Cpu}

structure Continue (c : Context) (l : Layout) (v : Input) (k : Stack)
    (p : Prefix) (key : KZGCommitment) (s : Cpu) : Prop extends Positioned c l v k p key s where
  access : Access c p.keys (reset (passed s))
  target : canonical (c.base + 518#64) = true
  back : canonical (c.base + BitVec.ofNat 64 (Rows.site .commitments).start) = true
  rights : Native.Rights c.auth (accepted p.keys key s) increment.ops

theorem Continue.initial (h : Continue c l v k p key s) :
    Initial c p.keys key (passed s) := by
  obtain ⟨sp,mem,_⟩ := h.toPositioned.frame
  refine ⟨h.toPositioned.start,?_,h.toPositioned.snapshot.contents,h.access,h.target⟩
  rw [Block.count,sp,mem,byteView_read64]
  exact h.table.count

theorem Continue.resume (h : Continue c l v k p key s) : Resume c p.keys key s := by
  refine ⟨⟨h.gate,h.multiply,h.initial⟩,?_,h.back,h.rights⟩
  rw [h.stack,h.toPositioned.snapshot.destination_eq]
  exact (h.table.room.location (by decide) h.lt).2.2

theorem Continue.effect (h : Continue c l v k p key s) :
    let u := resumed p.keys key s
    u.rip = c.base + BitVec.ofNat 64 (Rows.site .commitments).start ∧ Arrays.Keep s u ∧
    Table.State l v k (p.push key) (byteView u.mem) ∧ row u = BitVec.ofNat 64 (p.push key).size := by
  obtain ⟨pc,keep,mem,r⟩ := h.resume.effect
  refine ⟨pc,keep,?_,?_⟩
  · rw [mem,h.toPositioned.snapshot.changes_eq,h.stack]
    exact (h.table.push h.lt h.bytes).stack 104#64 _ (.inr rfl)
  · rw [r,h.idx,(p.growth key).2.2,BitVec.ofNat_add]
    rfl

theorem Continue.paired (h : Continue c l v k p key s) (g : Continue c l v k p key t) :
    ∃ log, Spill.Path c s log (resumed p.keys key s) ∧
      Spill.Path c t log (resumed p.keys key t) ∧
      log.length ≤ 51 + 42 * p.size := by
  have pub := h.toPositioned.snapshot.public g.toPositioned.snapshot
  obtain ⟨log,a,b,n⟩ := h.resume.paired g.resume (h.stack.trans g.stack.symm) pub
  have bound := Walk.bound p.keys key
  have size := p.sizes.1
  exact ⟨log,a,b,by omega⟩

#print axioms Continue.initial
#print axioms Continue.resume
#print axioms Continue.effect
#print axioms Continue.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search
