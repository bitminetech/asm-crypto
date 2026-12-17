import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Success
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86ValidationRun
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

open Crypto.Baseline (Address Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Environment)
open Crypto.X86_64.Linked (LinkedSchedule)

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (AccessEvent EnvironmentAccess)
open Crypto.X86_64 (platformState byteView_write64)

variable {base : Address} {s u v w : Cpu} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {auth : Authority} {adx : Bool}
variable {r d : Runtime base b q fixed adx auth} {tick : Nat} {es : Trace}

open Crypto.Reference.KzgCellIndices (check)
variable {x y z t : Point}

open Iteration (Record record)
variable {f g : Record} {n m ta tb : Nat}

variable {entries : Array CellChallenge.Entry}

open Crypto.Kzg.CellChallenge.X86_64
open Crypto.Kzg.CellChallenge.X86_64.Guard
open Crypto.HMACSHA256 (stackRegion_valid frame_base_end)
variable {image : Crypto.Kzg.CellChallenge.X86_64.Image}

open EthLib.Base.ByteOrder (toLE)
open Crypto.P256.ModAdd.X86_64 (readLimbs)

namespace Success

def first (base sp : Address) (b : Buffers) (q : Request) (es : Trace) :=
  DigestArgs.before base sp b q ++ record es

def last (base sp : Address) (es : Trace) :=
  record (StatusSite.hash.events base sp 0) ++ EncoderArgs.before base sp ++ record es

theorem of_calls {o p : Point} {tail : Trace} {u' : Cpu}
    (a : DigestArgs.Sent r entries tick x y v) (m : DigestImage r image) (df : x.cpu.flags.df = false)
    (hash : a.Wide m df (tick + (DigestArgs.before base r.top b q).length) es z)
    (leg : Leg r (tick + (first base r.top b q es).length) z (record (StatusSite.hash.events base r.top 0)) t)
    (send : EncoderArgs.Sent r entries
      (tick + (first base r.top b q es).length + (record (StatusSite.hash.events base r.top 0)).length) t o u')
    (code : EncoderImage r)
    (write : send.Run code
      (tick + (first base r.top b q es).length + (record (StatusSite.hash.events base r.top 0)).length +
       (EncoderArgs.before base r.top).length) tail p) :
    Success r image tick x (first base r.top b q es ++ last base r.top tail) p := by
  have ok := EncoderArgs.Sent.success write
  refine ⟨⟨_,_,z,.done a m df hash,.done leg send code write,rfl⟩,
    EncoderArgs.Sent.active write,
    hash.saved.1.trans (leg.held.spills.trans (EncoderArgs.Sent.saved write)),
    (hash.anchor.trans (Anchor.of_fixed image leg.held.platform)).trans
      (Anchor.of_fixed image (EncoderArgs.Sent.platform write)),ok.1,ok.2,
    send.value code write,?_⟩
  simp only [first,last,successBudget,List.length_append]
  exact Nat.add_le_add (Nat.add_le_add_left hash.budget _)
    (Nat.add_le_add_left (by rw [Iteration.record_length];exact write.bound) _)

theorem pair (level : r.top = d.top) (lm : DigestImage r image) (rm : DigestImage d image)
    (le : EncoderImage r) (re : EncoderImage d)
    (ta tb : Nat) (a : Active r x) (c : Active d y)
    (tr : Transcript b q entries) (atHash : ReadyAt base b q .hashArgs x.cpu y.cpu)
    (df : x.cpu.flags.df = false) (dg : y.cpu.flags.df = false)
    (ca : x.cpu.regs.get .rax = BitVec.ofNat 64 q.n)
    (cb : y.cpu.regs.get .rax = BitVec.ofNat 64 q.n)
    : ∃ f z t, Success r image ta x f z ∧ Success d image tb y f t := by
  obtain ⟨left,right,pc,loc⟩ := atHash
  obtain ⟨i,_,west⟩ := DigestArgs.send a left tr pc ca ta
  obtain ⟨j,_,east⟩ := DigestArgs.send c right tr loc cb tb
  obtain ⟨xs,o,p,hw,he⟩ := west.wide_pair lm df east rm level dg
    (ta + (DigestArgs.before base r.top b q).length) (tb + (DigestArgs.before base d.top b q).length)
  let l := ta + (first base r.top b q xs).length
  let k := tb + (first base d.top b q xs).length
  obtain ⟨u,leg,ready⟩ := Hashed.advance hw.active (west.completed lm df hw) l
  obtain ⟨v,step,next⟩ := Hashed.advance he.active (east.completed rm dg he) k
  obtain ⟨_,_,send⟩ := EncoderArgs.send leg.active ready (l + (record (StatusSite.hash.events base r.top 0)).length)
  obtain ⟨_,_,other⟩ := EncoderArgs.send step.active next (k + (record (StatusSite.hash.events base d.top 0)).length)
  obtain ⟨ys,z,t,runA,runB⟩ := send.pair le other re level
    (l + (record (StatusSite.hash.events base r.top 0)).length + (EncoderArgs.before base r.top).length)
    (k + (record (StatusSite.hash.events base d.top 0)).length + (EncoderArgs.before base d.top).length)
  have good := of_calls west lm df hw leg send le runA
  have done := of_calls east rm dg he step other re runB
  rw [← level] at done
  exact ⟨_,z,t,good,done⟩

#print axioms of_calls
#print axioms pair
end Success
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
