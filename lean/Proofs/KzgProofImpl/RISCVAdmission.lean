import Proofs.KzgProofImpl.Batch
import Proofs.KzgProofImpl.RISCVRuntime

set_option autoImplicit false
namespace Crypto.Kzg.ProofImpl.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

def nested (c : Context) (s : CPU) : BatchInverse.RISCV64.Context := ⟨s⟩

structure AtBatch (c : Context) (s : CPU) : Prop where
  ready : Ready c s
  pc : s.pc = c.child
  sp : s.reg 2#5 = c.frame.low
  args : BatchInverse.RISCV64.args s = (c.req.batch c.count).args

variable {c : Context} {s : CPU}

theorem AtBatch.request (h : AtBatch c s) :
    (nested c s).req = c.req.batch c.count := by
  change BatchInverse.Request.read (view s) (BatchInverse.RISCV64.args s) = _
  rw [h.args]
  exact batch_read _ h.ready.countValue

theorem AtBatch.space (h : AtBatch c s) : Child c.frame (nested c s).frame := by
  refine h.ready.layout.childStack 0 ?_ ?_ ?_ ?_
  · simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.sub_zero] using h.sp
  · change 464 + 0 ≤ 1616
    decide
  · change 64 + 112 ≤ 176
    decide
  · change (0 + 176) % 16 = 0
    decide

theorem AtBatch.inv (h : AtBatch c s) : (nested c s).inv = c.inv := by
  change BatchInverse.RISCV64.receiver s.pc .invert = _
  rw [h.pc]

theorem AtBatch.tables (h : AtBatch c s) :
    BatchInverse.RISCV64.Inversion.Constants (nested c s).frame (nested c s).inv s := by
  rw [h.inv]
  have d := h.ready.tables
  have inside := fun p hit => h.ready.layout.child p (h.space.area.inside p hit)
  exact {
    invCode := d.invCode
    invAlign := d.invAlign
    invExtent := d.invExtent
    invAway := disjoint_part d.invAway inside
    code := d.code
    codeValid := d.codeValid
    exec := d.exec
    codeAlignment := d.codeAlignment
    exponentExtent := d.exponentExtent
    exponentAligned := d.exponentAligned
    exponentRead := d.exponentRead
    oneExtent := d.oneExtent
    oneAligned := d.oneAligned
    oneRead := d.oneRead
    oneMatch := d.oneMatch
    poolExtent := d.poolExtent
    poolAligned := d.poolAligned
    poolRead := d.poolRead
    modulusMatch := d.modulusMatch
    inverseMatch := d.inverseMatch
    codeAway := fun i => disjoint_part (d.codeAway i) inside
    poolAway := disjoint_part d.poolAway inside
    oneAway := disjoint_part d.oneAway inside
    expAway := disjoint_part d.expAway inside
    literal := d.literal
  }

theorem AtBatch.separate (h : AtBatch c s) :
    BatchInverse.RISCV64.Inversion.Separate (nested c s).req (nested c s).inv := by
  rw [h.inv,h.request]
  have d := h.ready.apart
  have ok := h.ready.layout.valid
  exact ⟨d.one.batch ok _,d.pool.batch ok _,d.exp.batch ok _,d.mul.batch ok _⟩

theorem AtBatch.admission (h : AtBatch c s) : BatchInverse.RISCV64.Ready (nested c s) s := by
  have l := h.ready.layout
  have addr : (nested c s).base = c.child := h.pc
  have batchLayout := l.batchLayout h.ready.size h.space
  rw [← h.request] at batchLayout
  refine ⟨batchLayout,h.tables,h.separate,?_,?_,?_,?_,?_,?_⟩
  · rw [addr]
    exact ⟨fun i => h.ready.code.bytes (.child i),fun i => h.ready.code.readOnly (.child i)⟩
  · rw [addr];exact h.ready.batchExec
  · rw [h.inv];exact h.ready.invExec
  · intro p hp
    rw [h.request] at hp
    exact (l.batchRead h.space hp).elim (h.ready.read p) (h.ready.countRead p)
  · intro p hp
    rw [h.request] at hp
    exact h.ready.write p (l.batchWrite h.space hp)
  · rw [h.inv];exact h.ready.suffix

end Crypto.Kzg.ProofImpl.RISCV64
