import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVEncoderArgs
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVEncoderAdmission
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

open Crypto.Baseline (Address Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64.Linked (Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.RISCV64 (MemorySchedule)
open Crypto.RISCV64.SailPort

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (AccessEvent EnvironmentAccess)
open Crypto.KzgValidateG1.RISCV64 (Event)

variable {base : Address} {s u v w : CPU} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {r d : Runtime base b q fixed} {tick : Nat} {es : Trace}

open Crypto.Reference.KzgCellIndices (check)
variable {x y z t : Point}

open Iteration (Record record)
variable {f g : Record} {n m ta tb : Nat}

variable {entries : Array CellChallenge.Entry}

open Crypto.Kzg.FrToBytes.RISCV64
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)

structure EncoderImage (r : Runtime base b q fixed) : Prop where
  rom : ∀ u, Unaltered fixed r.start u → ComputeImage (CallSite.encode.target base) u
  constants : fixed (constantsRegion (CallSite.encode.target base))
  images : ∀ i, fixed (imageRegion (CallSite.encode.target base) i)

namespace EncoderArgs

def before (base sp : Address) :=
  record (report base sp) ++ record (CallSite.encode.events base sp)

structure Sent (r : Runtime base b q fixed) (entries : Array CellChallenge.Entry) (tick : Nat)
    (x y : Point) (v : CPU) : Prop where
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
      (launch.held r.entry)⟩

namespace Sent
variable (a : Sent r entries tick x y v) (m : EncoderImage r)

theorem admitted (a : Sent r entries tick x y v) (m : EncoderImage r) :
    EncodeEntry b q (stack r.start) fixed (CallSite.encode.target base) y.cpu := by
  exact a.launch.encoder a.pending.transcript.ready a.pending.input a.pending.output
    (m.rom _ a.incoming.carried.image) (a.incoming.rights r.initial) (r.image.link _)
    m.constants m.images

theorem digest (a : Sent r entries tick x y v) : DigestAt b q entries y.cpu := by
  unfold DigestAt
  rw [a.launch.memory]
  exact a.pending.digest

abbrev Run (a : Sent r entries tick x y v) (m : EncoderImage r)
    (k : Nat) (es : Trace) (z : Point) :=
  Crypto.Kzg.FrToBytes.RISCV64.Nested.Run (parent := (ownership b (stack r.start) fixed))
    ((a.admitted m).encoder r.entry.regions) r.env k y.machine es z.machine z.cpu

theorem pair {kb : Nat} (other : Sent d entries kb z t w) (ri : EncoderImage d)
    (level : r.top = d.top) (la lb : Nat) :
    ∃ es u o, a.Run m la es u ∧ other.Run ri lb es o := by
  have eq : r.start.reg 2#5 = d.start.reg 2#5 := by unfold Runtime.top at level;bv_omega
  have level' : y.cpu.reg 2#5 = t.cpu.reg 2#5 := by rw [a.launch.frame.level,other.launch.frame.level,eq]
  have h := a.admitted m
  have g := other.admitted ri
  have data : SamePublic (h.encoder r.entry.regions) (g.encoder d.entry.regions) :=
    ⟨level',h.input.trans g.input.symm,h.dest.trans g.dest.symm,a.launch.link.trans other.launch.link.symm⟩
  obtain ⟨left,endu,u,proofu⟩ :=
    Crypto.Kzg.FrToBytes.RISCV64.Nested.run (parent := (ownership b (stack r.start) fixed))
      (h.encoder r.entry.regions) r.env la y.machine h.delegate.protects h.delegate.exclusive
      r.ram a.incoming.board a.incoming.agrees (fun i => EncodeEntry.code r.env i h r.entry.regions)
  obtain ⟨right,endo,o,proofo⟩ :=
    Crypto.Kzg.FrToBytes.RISCV64.Nested.run (parent := (ownership b (stack d.start) fixed))
      (g.encoder d.entry.regions) d.env lb t.machine g.delegate.protects g.delegate.exclusive
      d.ram other.incoming.board other.incoming.agrees (fun i => EncodeEntry.code d.env i g d.entry.regions)
  have same := Crypto.Kzg.FrToBytes.RISCV64.Nested.public_events data proofu.fixed proofo.fixed
  subst right
  exact ⟨left,⟨u,endu⟩,⟨o,endo⟩,proofu,proofo⟩

theorem value {k : Nat} (run : a.Run m k es z) :
    reference b.scratch.bytes q =
      (statusWord z.cpu,some (toLE 32 (readLimbs z.cpu.mem b.challenge).value)) :=
  (a.admitted m).output r.entry.regions a.pending.transcript a.digest run.result

#print axioms pair
#print axioms value
end Sent
end EncoderArgs
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
