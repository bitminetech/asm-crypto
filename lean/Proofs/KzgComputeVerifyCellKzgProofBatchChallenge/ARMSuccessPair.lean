import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMSuccess
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMValidationRun
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

open Crypto.Baseline (Address Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Linked (LinkedSchedule)

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (AccessEvent EnvironmentAccess)

variable {base : Address} {s u v w : State} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {r d : Runtime base b q fixed} {tick : Nat} {es : Trace}

open Crypto.Reference.KzgCellIndices (check)
variable {x y z t : Point}

open Iteration (Record record)
variable {f g : Record} {n m ta tb : Nat}

variable {entries : Array CellChallenge.Entry}

open Crypto.Kzg.CellChallenge.ARM64
open Crypto.Kzg.CellChallenge.ARM64.Qualified
open Crypto.HMACSHA256 (stackRegion_valid frame_base_end)
variable {image : Crypto.Kzg.CellChallenge.ARM64.Image}

open EthLib.Base.ByteOrder (toLE)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

namespace Success

def first (base sp : Address) (b : Buffers) (q : Request) (es : Trace) :=
  DigestArgs.before base sp b q ++ record es

def last (base sp : Address) (es : Trace) :=
  record (StatusSite.hash.events base sp 0) ++ EncoderArgs.before base sp ++ record es

theorem of_calls {o p : Point} {tail : Trace} {u' : State} {fp : BitVec 32}
    (a : DigestArgs.Sent r entries tick x y v) (m : DigestImage r image)
    (hash : a.Wide m fp (tick + (DigestArgs.before base r.top b q).length) es z)
    (leg : Leg r (tick + (first base r.top b q es).length) z (record (StatusSite.hash.events base r.top 0)) t)
    (send : EncoderArgs.Sent r entries
      (tick + (first base r.top b q es).length + (record (StatusSite.hash.events base r.top 0)).length) t o u')
    (code : EncoderImage r)
    (write : send.Run code fp
      (tick + (first base r.top b q es).length + (record (StatusSite.hash.events base r.top 0)).length +
       (EncoderArgs.before base r.top).length) tail p) :
    Success r image fp tick x (first base r.top b q es ++ last base r.top tail) p := by
  have ok := EncoderArgs.Sent.success write
  refine ⟨⟨_,_,z,.done a m hash,.done leg send code write,rfl⟩,
    EncoderArgs.Sent.active write,
    hash.saved.1.trans (leg.held.spills.trans (EncoderArgs.Sent.saved write)),
    (hash.anchor.trans (Anchor.of_fixed image leg.held.platform)).trans
      (Anchor.of_fixed image (EncoderArgs.Sent.platform write)),ok.1,ok.2,
    send.value code write,?_⟩
  simp only [first,last,successBudget,List.length_append]
  exact Nat.add_le_add (Nat.add_le_add_left hash.budget _)
    (Nat.add_le_add_left (by rw [Iteration.record_length];exact write.bound) _)

theorem pair (level : r.top = d.top) (lm : DigestImage r image) (rm : DigestImage d image)
    (le : EncoderImage r) (re : EncoderImage d) (fp fq : BitVec 32)
    (ta tb : Nat) (a : Active r x) (c : Active d y)
    (tr : Transcript b q entries) (atHash : ReadyAt base b q .hashArgs x.cpu y.cpu)
    : ∃ f z t, Success r image fp ta x f z ∧ Success d image fq tb y f t := by
  obtain ⟨left,right,pc,loc⟩ := atHash
  obtain ⟨i,_,west⟩ := DigestArgs.send a left tr pc ta
  obtain ⟨j,_,east⟩ := DigestArgs.send c right tr loc tb
  obtain ⟨xs,o,p,hw,he⟩ := west.wide_pair lm east rm level fp fq
    (ta + (DigestArgs.before base r.top b q).length) (tb + (DigestArgs.before base d.top b q).length)
  let l := ta + (first base r.top b q xs).length
  let k := tb + (first base d.top b q xs).length
  obtain ⟨u,leg,ready⟩ := Hashed.advance hw.active (west.completed lm hw) l
  obtain ⟨v,step,next⟩ := Hashed.advance he.active (east.completed rm he) k
  obtain ⟨_,_,send⟩ := EncoderArgs.send leg.active ready (l + (record (StatusSite.hash.events base r.top 0)).length)
  obtain ⟨_,_,other⟩ := EncoderArgs.send step.active next (k + (record (StatusSite.hash.events base d.top 0)).length)
  obtain ⟨ys,z,t,runA,runB⟩ := send.pair le other re level fp fq
    (l + (record (StatusSite.hash.events base r.top 0)).length + (EncoderArgs.before base r.top).length)
    (k + (record (StatusSite.hash.events base d.top 0)).length + (EncoderArgs.before base d.top).length)
  have good := of_calls west lm hw leg send le runA
  have done := of_calls east rm he step other re runB
  rw [← level] at done
  exact ⟨_,z,t,good,done⟩

#print axioms of_calls
#print axioms pair
end Success
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
