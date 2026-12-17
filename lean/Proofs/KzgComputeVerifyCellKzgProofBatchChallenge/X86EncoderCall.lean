import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86EncoderArgs
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86EncoderAdmission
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

open Crypto.Kzg.FrToBytes.X86_64
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)

structure EncoderImage (r : Runtime base b q fixed adx auth) : Prop where
  rom : ∀ u, Unaltered fixed r.start u → ComputeImage (CallSite.encode.target base) u auth
  constants : fixed (constantsRegion (CallSite.encode.target base))
  images : ∀ i, fixed (imageRegion (CallSite.encode.target base) i)

namespace EncoderArgs

def before (base sp : Address) :=
  record (report base sp) ++ record (CallSite.encode.events base sp)

structure Sent (r : Runtime base b q fixed adx auth) (entries : Array CellChallenge.Entry) (tick : Nat)
    (x y : Point) (v : Cpu) : Prop where
  path : Route r tick x (before base r.top) y
  pending : EncoderArgs base b q entries v
  incoming : Available r y
  launch : Launch r.start v y.cpu .encode base
  held : HeldFrame r.start b x.cpu y.cpu

theorem send (a : Active r x) (h : ToEncode base b q entries x.cpu)
    (tick : Nat) : ∃ y v, Sent r entries tick x y v := by
  obtain ⟨z,start,args⟩ := prepare a h tick
  obtain ⟨y,v,call,avail,c,launch⟩ :=
    start.active.dispatch (tick + (record (report base r.top)).length) args.pc
  exact ⟨y,v,.join start.path (.items (.wrap call)),c.encoderArgs args,avail,launch,
    (start.held.trans (c.held r.entry)).trans
      (launch.held r.entry (call.platform.trans c.platform.symm))⟩

namespace Sent
variable (a : Sent r entries tick x y v) (m : EncoderImage r)

theorem admitted (a : Sent r entries tick x y v) (m : EncoderImage r) :
    EncodeEntry b q (stack r.start) fixed (CallSite.encode.target base) auth y.cpu := by
  exact a.launch.encoder r.entry a.pending.transcript.ready a.pending.input a.pending.output
    (m.rom _ a.incoming.carried.image) r.rights (r.image.link _)
    m.constants m.images (a.launch.live.symm.trans a.incoming.live)

theorem digest (a : Sent r entries tick x y v) : DigestAt b q entries y.cpu := by
  have ready := a.pending.transcript.ready
  apply a.pending.digest.transfer ready
  apply a.launch.away
  exact fun p h => r.entry.regions.stackStorage p
    ⟨a.launch.frame.held p h.1,(ready.inside b.field (by simp)).2 p h.2⟩

abbrev Run (a : Sent r entries tick x y v) (m : EncoderImage r)
    (k : Nat) (es : Trace) (z : Point) :=
  Crypto.Kzg.FrToBytes.X86_64.Nested.Run (parent := (ownership b (stack r.start) fixed))
    ((a.admitted m).encoder r.entry.regions) r.env k es z.cpu

theorem pair {kb : Nat} (other : Sent d entries kb z t w) (ri : EncoderImage d)
    (level : r.top = d.top) (la lb : Nat) :
    ∃ es u o, a.Run m la es u ∧ other.Run ri lb es o := by
  have eq : r.start.regs.get .rsp = d.start.regs.get .rsp := by unfold Runtime.top at level;bv_omega
  have level' : y.cpu.regs.get .rsp = t.cpu.regs.get .rsp := by rw [a.launch.frame.level,other.launch.frame.level,eq]
  have h := a.admitted m
  have g := other.admitted ri
  have data : SamePublic (h.encoder r.entry.regions) (g.encoder d.entry.regions) :=
    ⟨level',h.input.trans g.input.symm,h.dest.trans g.dest.symm,a.launch.link.trans other.launch.link.symm⟩
  obtain ⟨left,u,proofu⟩ :=
    Crypto.Kzg.FrToBytes.X86_64.Nested.run (parent := (ownership b (stack r.start) fixed))
      (h.encoder r.entry.regions) r.env la h.delegate.protects h.delegate.exclusive
  obtain ⟨right,o,proofo⟩ :=
    Crypto.Kzg.FrToBytes.X86_64.Nested.run (parent := (ownership b (stack d.start) fixed))
      (g.encoder d.entry.regions) d.env lb g.delegate.protects g.delegate.exclusive
  have same := Crypto.Kzg.FrToBytes.X86_64.Nested.public_events data proofu.fixed proofo.fixed
  subst right
  exact ⟨left,⟨u⟩,⟨o⟩,proofu,proofo⟩

theorem value {k : Nat} (run : a.Run m k es z) :
    reference b.scratch.bytes q =
      (statusWord z.cpu,some (toLE 32 (readLimbs z.cpu.mem b.challenge).value)) :=
  (a.admitted m).output r.entry.regions a.pending.transcript a.digest run.result

#print axioms pair
#print axioms value
end Sent
end EncoderArgs
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
