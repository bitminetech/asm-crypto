import Proofs.KzgExtendedCells.Reference
import Proofs.KzgVerifyBlobKzgProof.RISCVHashInvoke

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {v : Input} {l : Layout} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.KzgVerifyBlobKzgProof.Image

variable {b : CPU}


open Wrapper.Follow
variable {c : Calculation}

open Crypto.Kzg.Challenge.RISCV64 (HashArgs BlobVerifierSite BlobRun trace_public SamePublic)
variable {img : Crypto.Kzg.Challenge.RISCV64.Image}

open Crypto.BlsFp6Mul.RISCV64 (view restricted_read64 restricted_read8 view_mem)

open Crypto.Kzg.ExtendedCells (serialized)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.ChaCha20 (readBytes)
open EthLib.Base.ByteOrder (toLE)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Kzg.Challenge.RISCV64 (resultRegion exclusiveRegions)

variable (p : Entry l v base a) (h : CalcLaunch l v base a s .challenge) (site : BlobVerifierSite img (base + BitVec.ofInt 64 (delta .challenge)) (hashView img base s))
variable {events : List (List Access)}
theorem hash_scalar (x : CPU) (p : Address) :
    toLE 32 (Crypto.P256.ModAdd.RISCV64.readLimbs x.mem p).value = readBytes x.mem p 32 := by
  rw [← serialized]
  rfl

theorem hash_registers (run : BlobRun (hashCall p h site) (view (Crypto.Kzg.Challenge.RISCV64.scope img (base + BitVec.ofInt 64 (delta .challenge)) s) t) events) :
    Registers l (stack a) t false := by
  have sp : t.reg 2#5 = (stack a).body := by
    exact run.result.stack.trans (h.sp.trans (BitVec.sub_zero _))
  exact ⟨sp,(run.result.saved 2).trans h.settings,
    (run.result.saved 3).trans h.blob,
    (run.result.saved 4).trans h.commitment,
    (run.result.saved 5).trans h.proof,
    (run.result.saved 7).trans h.valid,
    ⟨(run.result.saved 9).trans h.area,
     (run.result.saved 8).trans h.poly⟩⟩


theorem hash_value (run : BlobRun (hashCall p h site) (view (Crypto.Kzg.Challenge.RISCV64.scope img (base + BitVec.ofInt 64 (delta .challenge)) s) t) events) : Z l v (memory t) := by
  apply Z.of_hash
  change readBytes t.mem l.worker.z 32 = _
  rw [← hash_scalar t]
  have val := run.result.value
  change Crypto.Kzg.FrFromDigest.RISCV64.encode
    (readLimbs (view (Crypto.Kzg.Challenge.RISCV64.scope img (base + BitVec.ofInt 64 (delta .challenge)) s) t).mem (s.reg 13#5)) = Challenge.referenceBytes v.blob v.commitment at val
  rw [h.hashArgs.output] at val
  simp only [view_mem,readLimbs,restricted_read64] at val
  exact val

include h in
theorem hash_frame (w : Workspace l v)
    (x : Address) (st : ¬(Crypto.HMACSHA256.stackRegion (stack a).child 592).Contains x)
    (temp : ¬l.temp.Contains x) (out : ¬(l.worker.slot .z).Contains x) :
    ¬(Crypto.Kzg.Challenge.RISCV64.scope img (base + BitVec.ofInt 64 (delta .challenge)) s).exclusive x := by
  rintro ⟨r,hr,y⟩
  rcases h.hashArgs.writes r hr with rfl|rfl|rfl
  · exact out y
  · exact temp (w.hashWork x y)
  · exact st y

theorem hash_back (run : BlobRun (hashCall p h site) (view (Crypto.Kzg.Challenge.RISCV64.scope img (base + BitVec.ofInt 64 (delta .challenge)) s) t) events) (path : Crypto.Kzg.Challenge.RISCV64.SerialPath s events t)
    (frame : ∀ x, ¬(Crypto.Kzg.Challenge.RISCV64.scope img (base + BitVec.ofInt 64 (delta .challenge)) s).exclusive x → t.mem.cells x = s.mem.cells x) :
    Calculate l v base a t .evaluate := by
  have w : Workspace l v := ⟨p.inputs.valid,h.step.room⟩
  have step : Nested l (stack a) 592 (l.worker.slot .z) (memory s) (memory t) := by
    refine ⟨by change 592 ≤ 4064;decide,path.access,?_⟩
    intro x st temp out
    have no := hash_frame h (img := img) w x st temp out
    exact frame x no
  obtain ⟨trail,saved⟩ := step.output p.inputs w
  exact ⟨run.result.pc.trans h.link,hash_registers p h site run,
    ⟨h.step.room,h.step.trail.trans trail,h.step.saved.trans saved,
    ⟨(run.result.fixed 3#5 (.inl rfl)).trans h.step.fixed.gp,
     (run.result.fixed 4#5 (.inr rfl)).trans h.step.fixed.tp⟩⟩,
    h.cm.same w (step.slot p.inputs w .commitment (w.worker.distinct (by decide))),
    h.polynomial.keep w (step.poly p.inputs w),fun _ => hash_value p h site run⟩

#print axioms hash_scalar
#print axioms hash_registers
#print axioms hash_value
#print axioms hash_frame
#print axioms hash_back

end Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Stages
