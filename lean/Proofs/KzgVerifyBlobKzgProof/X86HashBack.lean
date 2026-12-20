import Proofs.KzgExtendedCells.Reference
import Proofs.KzgVerifyBlobKzgProof.X86HashInvoke

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {v : Input} {l : Layout} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.KzgVerifyBlobKzgProof.Image

variable {b : Cpu} {fast : Bool} {auth right : Authority}


open Wrapper.Follow
variable {c : Calculation}

open Crypto.Kzg.Challenge.X86_64 (HashArgs BlobVerifierSite BlobRun trace_public SamePublic)
variable {img : Crypto.Kzg.Challenge.X86_64.Image}
variable {child other : Authority}

open Crypto.Kzg.ExtendedCells (serialized)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.ChaCha20 (readBytes)
open EthLib.Base.ByteOrder (toLE)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.Kzg.Challenge.X86_64 (resultRegion exclusiveRegions)

variable (p : Entry l v base fast auth a) (h : CalcLaunch l v base fast a s .challenge) (site : BlobVerifierSite img (target .challenge fast base) s child) (df : s.flags.df = false)
variable {events : List Event}
theorem hash_scalar (x : Cpu) (p : Address) :
    toLE 32 (Crypto.P256.ModAdd.X86_64.readLimbs x.mem p).value = readBytes (Crypto.X86_64.byteView x.mem) p 32 := by
  rw [← serialized]
  simp only [residue,Crypto.P256.ModAdd.ARM64.readLimbs,Crypto.P256.ModAdd.X86_64.readLimbs]

theorem hash_registers (run : BlobRun (hashCall p h site df) t events) :
    Registers l (stack a) t false := by
  have sp : t.regs.get .rsp = (stack a).body := by
    refine run.result.stack.trans ?_
    change s.regs.get .rsp + 8#64 = _
    rw [h.sp]
    change (stack a).body - 8#64 + 8#64 = _
    bv_omega
  exact ⟨sp,(run.result.saved 0).trans h.settings,(run.result.saved 1).trans h.blob,
    (run.result.saved 2).trans h.commitment,(run.result.saved 3).trans h.proof,(run.result.saved 5).trans h.valid,
    (run.result.saved 4).trans h.poly,run.result.live⟩


theorem hash_value (run : BlobRun (hashCall p h site df) t events) : Z l v (memory t) := by
  apply Z.of_hash
  change readBytes (byteView t.mem) l.worker.z 32 = _
  rw [← hash_scalar t]
  have val := run.result.value
  rw [← h.actual.2.2.2]
  exact val

include h in
theorem hash_frame (w : Workspace l v)
    (x : Address) (st : ¬(Crypto.HMACSHA256.stackRegion (stack a).child 568).Contains x)
    (temp : ¬l.temp.Contains x) (out : ¬(l.worker.slot .z).Contains x) :
    ¬(Crypto.Kzg.Challenge.X86_64.scope img (target .challenge fast base) s).exclusive x := by
  rintro ⟨r,hr,y⟩
  rcases h.hashArgs.writes r hr with rfl|rfl|rfl
  · exact out y
  · exact temp (w.hashWork x y)
  · exact st y

theorem hash_back (run : BlobRun (hashCall p h site df) t events) :
    Calculate l v base a t .evaluate := by
  have w : Workspace l v := ⟨p.inputs.valid,h.step.room⟩
  have step : Nested l (stack a) 568 (l.worker.slot .z) (memory s) (memory t) := by
    refine ⟨by change 568 ≤ 3752;decide,Crypto.BlsHashToG2Point.X86_64.Stages.byte_retained _ _,?_⟩
    intro x st temp out
    have no := hash_frame h (img := img) w x st temp out
    change some (none,t.mem.read x) = some (none,s.mem.read x)
    exact congrArg (fun b => some (none,b)) (run.frame x no)
  obtain ⟨trail,saved⟩ := step.output p.inputs w
  exact ⟨run.result.returned.trans h.link,hash_registers p h site df run,
    ⟨h.step.room,h.step.trail.trans trail,h.step.saved.trans saved⟩,
    h.cm.same w (step.slot p.inputs w .commitment (w.worker.distinct (by decide))),
    h.polynomial.keep w (step.poly p.inputs w),fun _ => hash_value p h site df run⟩

#print axioms hash_scalar
#print axioms hash_registers
#print axioms hash_value
#print axioms hash_frame
#print axioms hash_back

end Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages
