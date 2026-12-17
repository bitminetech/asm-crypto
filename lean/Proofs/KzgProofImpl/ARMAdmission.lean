import Proofs.KzgProofImpl.Batch
import Proofs.KzgProofImpl.ARMRuntime

set_option autoImplicit false
namespace Crypto.Kzg.ProofImpl.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

def nested (c : Context) (s : State) : BatchInverse.ARM64.Context := ⟨s⟩

structure AtBatch (c : Context) (s : State) : Prop where
  ready : Ready c s
  pc : s.pc = c.child
  sp : s.sp = c.frame.low
  args : BatchInverse.ARM64.args s = (c.req.batch c.count).args

variable {c : Context} {s : State}

theorem AtBatch.request (h : AtBatch c s) :
    (nested c s).req = c.req.batch c.count := by
  change BatchInverse.Request.read (view s) (BatchInverse.ARM64.args s) = _
  rw [h.args]
  exact batch_read _ h.ready.countValue

theorem AtBatch.space (h : AtBatch c s) : Child c.frame (nested c s).frame := by
  refine h.ready.layout.childStack 0 ?_ ?_ ?_ ?_
  · simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.sub_zero] using h.sp
  · change 352 + 0 ≤ 1520
    decide
  · change 64 + 96 ≤ 160
    decide
  · change (0 + 160) % 16 = 0
    decide

theorem AtBatch.inv (h : AtBatch c s) : (nested c s).inv = c.inv := by
  change BatchInverse.ARM64.receiver s.pc .invert = _
  rw [h.pc]

theorem AtBatch.tables (h : AtBatch c s) :
    BatchInverse.ARM64.Inversion.Constants (nested c s).frame (nested c s).inv s := by
  rw [h.inv]
  have d := h.ready.tables
  have inside := fun p hit => h.ready.layout.child p (h.space.area.inside p hit)
  exact {
    invCode := d.invCode
    invExtent := d.invExtent
    invAway := disjoint_part d.invAway inside
    code := d.code
    multiply := d.multiply
    exponentAligned := d.exponentAligned
    codeValid := d.codeValid
    multiplyValid := d.multiplyValid
    constantsValid := d.constantsValid
    constantsAligned := d.constantsAligned
    oneValid := d.oneValid
    exponentValid := d.exponentValid
    readExponent := d.readExponent
    readOne := d.readOne
    readConstants := d.readConstants
    oneValue := d.oneValue
    constantsValue := d.constantsValue
    inverseValue := d.inverseValue
    codeAway := disjoint_part d.codeAway inside
    mulAway := disjoint_part d.mulAway inside
    poolAway := disjoint_part d.poolAway inside
    oneAway := disjoint_part d.oneAway inside
    expAway := disjoint_part d.expAway inside
    literal := d.literal
  }

theorem AtBatch.separate (h : AtBatch c s) :
    BatchInverse.ARM64.Inversion.Separate (nested c s).req (nested c s).inv := by
  rw [h.inv,h.request]
  have d := h.ready.apart
  have ok := h.ready.layout.valid
  exact ⟨d.one.batch ok _,d.pool.batch ok _,d.exp.batch ok _⟩

theorem AtBatch.admission (h : AtBatch c s) : BatchInverse.ARM64.Ready (nested c s) s := by
  have l := h.ready.layout
  have addr : (nested c s).base = c.child := h.pc
  have batchLayout := l.batchLayout h.ready.size h.space
  rw [← h.request] at batchLayout
  refine ⟨batchLayout,h.tables,h.separate,?_,?_,?_,?_⟩
  · rw [addr]
    have align := h.ready.aligned
    change (c.base + 19808#64).toNat % 4 = 0
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  · rw [addr];exact h.ready.childCode
  · intro p hp
    rw [h.request] at hp
    exact (l.batchRead h.space hp).elim (h.ready.read p) (h.ready.countRead p)
  · intro p hp
    rw [h.request] at hp
    exact h.ready.write p (l.batchWrite h.space hp)

end Crypto.Kzg.ProofImpl.ARM64
