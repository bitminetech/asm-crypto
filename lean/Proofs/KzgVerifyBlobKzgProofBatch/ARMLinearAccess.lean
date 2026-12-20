import Proofs.KzgVerifyBlobKzgProofBatch.ARMSeedPlan

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearStage
open Records (Context Events Movement)
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open Arm64 (State)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {caller s t u f z : State}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}

open Weights (cell array Literal usable)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
variable {a : Batch} {e : Events} {log : Initial.Trace}
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
open Crypto.Kzg.G1Lincomb.ARM64 (Rom)
open LinearArgs (ops offset call written)
variable {p : Bool} {trace : Trace} {seg : Segment} {j : Linear} {rom : Rom}

open Crypto.Kzg.BatchImages.Workspace (blobData blobMsm)
open Weights (headAddress)

theorem pgAddress (l : Caller.Layout) (v : Input) :
    l.work + 532488#64 + 144#64 * BitVec.ofNat 64 v.blobs.size =
    l.work + BitVec.ofNat 64 (8 + (532480 + 144*v.blobs.size)) := by
  rw [BitVec.add_assoc,← Nat.add_assoc,BitVec.ofNat_add (8+532480),BitVec.ofNat_mul]

theorem layout (j : Linear) (d : Tables l v s) :
    LinearArgs.Layout j (l.scratch v) v.blobs.size s := by
  refine ⟨d.positions.count,d.positions.scratch,?_,?_,?_⟩
  · cases j
    · exact d.positions.pg.trans (pgAddress l v)
    · exact d.positions.pg.trans (pgAddress l v)
    · exact d.columns.differences
  · cases j
    · exact d.columns.powers
    · exact d.columns.products
    · exact d.columns.powers
  · have eq : 532568 + 720 * v.blobs.size = blobMsm v.blobs.size := by
      unfold blobMsm blobData
      omega
    have loc := d.columns.msm
    rw [eq] at loc
    exact loc

structure StartAccess (ctx : Context) (rom : Rom) (j : Linear) (l : Caller.Layout)
    (v : Input) (s : State) extends Records.Installed ctx s where
  read : LinearArgs.Read j s
  write : LinearArgs.Store (Crypto.ARM64.Imported.runDecoded (LinearArgs.fetch j) s)
  after : (Calls.program ctx.profile ctx.base).CodeLoaded (written s)
  resources : Resources ctx rom j (l.scratch v) v.blobs.size (LinearStage.entry ctx j s)

def StartAccess.site (g : StartAccess ctx rom j l v s)
    (d : Records.Current l v caller s)
    (pos : s.pc = ctx.base + BitVec.ofNat 64 (offset j)) (live : s.status = .Running) :
    Site ctx rom j (l.scratch v) v.blobs.size s := by
  refine ⟨⟨layout j d.tables,pos,g.profile,g.code,live,g.read,g.write,g.after⟩,_,rfl,g.resources⟩

#print axioms pgAddress
#print axioms layout
#print axioms StartAccess.site
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearStage
