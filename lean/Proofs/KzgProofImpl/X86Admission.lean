import Proofs.KzgProofImpl.Batch
import Proofs.KzgProofImpl.X86Runtime

set_option autoImplicit false
namespace Crypto.Kzg.ProofImpl.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

def nested (c : Context) (s : Cpu) : BatchInverse.X86_64.Context := ⟨s,c.adx,c.auth⟩

structure AtBatch (c : Context) (s : Cpu) : Prop where
  ready : Ready c s
  pc : s.rip = c.child
  sp : s.regs.get .rsp = c.frame.low - 8#64
  args : BatchInverse.X86_64.args s = (c.req.batch c.count).args

variable {c : Context} {s : Cpu}

theorem AtBatch.request (h : AtBatch c s) :
    (nested c s).req = c.req.batch c.count := by
  change BatchInverse.Request.read (view s) (BatchInverse.X86_64.args s) = _
  rw [h.args]
  exact batch_read _ h.ready.countValue

theorem AtBatch.space (h : AtBatch c s) : Child c.frame (nested c s).frame := by
  refine h.ready.layout.childStack 8 ?_ ?_ ?_ ?_
  · exact h.sp
  · change 328 + 8 ≤ 1488
    decide
  · change 64 + 48 ≤ 120
    decide
  · change (8 + 120) % 16 = 0
    decide

theorem AtBatch.inv (h : AtBatch c s) : (nested c s).inv = c.inv := by
  change BatchInverse.X86_64.receiver c.adx s.rip .invert = _
  rw [h.pc]

theorem AtBatch.tables (h : AtBatch c s) :
    BatchInverse.X86_64.Inversion.Constants (nested c s).frame (nested c s).inv c.auth s := by
  rw [h.inv]
  have d := h.ready.tables
  have inside := fun p hit => h.ready.layout.child p (h.space.area.inside p hit)
  exact {
    invCode := d.invCode
    invExec := d.invExec
    invExtent := d.invExtent
    invAway := disjoint_part d.invAway inside
    code := d.code
    codeExtent := d.codeExtent
    codeAccess := d.codeAccess
    product := d.product
    productExtent := d.productExtent
    productAccess := d.productAccess
    oneExtent := d.oneExtent
    oneRead := d.oneRead
    oneMatch := d.oneMatch
    expExtent := d.expExtent
    expRead := d.expRead
    poolExtent := d.poolExtent
    poolRead := d.poolRead
    modulusMatches := d.modulusMatches
    inverseMatches := d.inverseMatches
    codeAway := fun i => disjoint_part (d.codeAway i) inside
    mulAway := disjoint_part d.mulAway inside
    poolAway := disjoint_part d.poolAway inside
    oneAway := disjoint_part d.oneAway inside
    expAway := disjoint_part d.expAway inside
    literal := d.literal
  }

theorem AtBatch.separate (h : AtBatch c s) :
    BatchInverse.X86_64.Inversion.Separate (nested c s).req (nested c s).inv := by
  rw [h.inv,h.request]
  have d := h.ready.apart
  have ok := h.ready.layout.valid
  exact ⟨d.one.batch ok _,d.pool.batch ok _,d.exp.batch ok _⟩

theorem AtBatch.admission (h : AtBatch c s) : BatchInverse.X86_64.Ready (nested c s) s := by
  have l := h.ready.layout
  have addr : (nested c s).base = c.child := h.pc
  have batchLayout := l.batchLayout h.ready.size h.space
  rw [← h.request] at batchLayout
  refine ⟨batchLayout,h.tables,h.separate,?_,?_,?_,?_,?_⟩
  · rw [addr];exact h.ready.childCode
  · rw [addr];exact h.ready.childRights
  · intro p hp
    rw [h.request] at hp
    exact (l.batchRead h.space hp).elim (h.ready.read p) (h.ready.countRead p)
  · intro p hp
    rw [h.request] at hp
    exact h.ready.write p (l.batchWrite h.space hp)
  · rw [h.inv];exact h.ready.pool

end Crypto.Kzg.ProofImpl.X86_64
