import Proofs.KzgExtendedCells.Reference
import Proofs.KzgVerifyBlobKzgProof.ARMHashInvoke

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.VerifyBlobKzgProof.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {v : Input} {l : Layout} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.KzgVerifyBlobKzgProof.Image

variable {b : State}

open Crypto.BlsHashToG2Point.ARM64 (returned)
variable {fast : Bool}


open Wrapper.Follow
variable {c : Calculation}

open Crypto.Kzg.Challenge.ARM64 (HashArgs BlobVerifierSite BlobRun trace_public SamePublic)
variable {img : Crypto.Kzg.Challenge.ARM64.Image}

open Crypto.Kzg.ExtendedCells (serialized)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.ChaCha20 (readBytes)
open EthLib.Base.ByteOrder (toLE)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.Challenge.ARM64 (resultRegion exclusiveRegions)

variable (p : Entry l v base a) (h : CalcLaunch l v base fast a s .challenge) (site : BlobVerifierSite img (base + BitVec.ofInt 64 (delta .challenge)) s)
variable {events : List InstructionObservation}
theorem hash_scalar (x : State) (p : Address) :
    toLE 32 (Crypto.P256.ModAdd.ARM64.readLimbs x.mem p).value = readBytes x.mem p 32 := by
  rw [← serialized]
  rfl

theorem hash_registers (run : BlobRun (hashCall p h site) t events) :
    Registers l (stack a) t false := by
  have sp : t.sp = (stack a).body := by
    exact run.result.abi.stack.trans (h.sp.trans (BitVec.sub_zero _))
  exact ⟨sp,(congrFun run.result.abi.nonvolatile 1).trans h.settings,(congrFun run.result.abi.nonvolatile 2).trans h.blob,
    (congrFun run.result.abi.nonvolatile 3).trans h.commitment,(congrFun run.result.abi.nonvolatile 4).trans h.proof,(congrFun run.result.abi.nonvolatile 6).trans h.valid,
    ⟨(congrFun run.result.abi.nonvolatile 8).trans h.area,(congrFun run.result.abi.nonvolatile 7).trans h.poly⟩,run.result.live⟩


theorem hash_value (run : BlobRun (hashCall p h site) t events) : Z l v (memory t) := by
  apply Z.of_hash
  change readBytes t.mem l.worker.z 32 = _
  rw [← hash_scalar t]
  have val := run.result.value
  rw [← h.actual.2.2.2]
  exact val

include h in
theorem hash_frame (w : Workspace l v)
    (x : Address) (st : ¬(Crypto.HMACSHA256.stackRegion (stack a).child 512).Contains x)
    (temp : ¬l.temp.Contains x) (out : ¬(l.worker.slot .z).Contains x) :
    ¬(Crypto.Kzg.Challenge.ARM64.scope img (base + BitVec.ofInt 64 (delta .challenge)) s).exclusive x := by
  rintro ⟨r,hr,y⟩
  rcases h.hashArgs.writes r hr with rfl|rfl|rfl
  · exact out y
  · exact temp (w.hashWork x y)
  · exact st y

theorem hash_back (run : BlobRun (hashCall p h site) t events) (profile : img.fast = fast) :
    Calculate l v base fast a t .evaluate := by
  have w : Workspace l v := ⟨p.inputs.valid,h.step.room⟩
  have step : Nested l (stack a) 512 (l.worker.slot .z) (memory s) (memory t) := by
    refine ⟨by change 512 ≤ 3952;decide,run.access,?_⟩
    intro x st temp out
    have no := hash_frame h (img := img) w x st temp out
    exact run.frame x no
  obtain ⟨trail,saved⟩ := step.output p.inputs w
  exact ⟨run.result.returned.trans h.link,hash_registers p h site run,
    ⟨h.step.room,h.step.trail.trans trail,h.step.saved.trans saved,
    h.step.fixed.trans ⟨congrFun run.result.abi.nonvolatile 0,run.result.abi.vectors,
      fun slow => run.result.abi.scalar (profile.trans slow),run.result.abi.fpsr,run.result.abi.threadPointer⟩⟩,
    h.cm.same w (step.slot p.inputs w .commitment (w.worker.distinct (by decide))),
    h.polynomial.keep w (step.poly p.inputs w),fun _ => hash_value p h site run⟩

#print axioms hash_scalar
#print axioms hash_registers
#print axioms hash_value
#print axioms hash_frame
#print axioms hash_back

end Crypto.Kzg.VerifyBlobKzgProof.ARM64.Stages
