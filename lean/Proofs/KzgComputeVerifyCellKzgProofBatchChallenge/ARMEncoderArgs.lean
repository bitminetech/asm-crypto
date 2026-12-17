import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMDigestReturn
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMEncodePair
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

open Crypto.Kzg.FrToBytes.ARM64
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)

structure EncoderArgs (base : Address) (b : Buffers) (q : Request) (entries : Array CellChallenge.Entry)
    (s : State) : Prop where
  transcript : Transcript b q entries
  pc : AtCall base .encode s
  input : s.readReg64 .x0 = b.field.base
  output : s.readReg64 .x1 = b.challenge
  digest : DigestAt b q entries s

theorem Coupled.encoderArgs (c : Coupled (ownership b stk fixed) s u)
    (h : EncoderArgs base b q entries s) : EncoderArgs base b q entries u :=
  ⟨h.transcript,c.pc.trans h.pc,(c.regs _).trans h.input,(c.regs _).trans h.output,
    c.digest h.transcript.ready h.digest⟩

namespace EncoderArgs

def events (pc sp : Address) : Trace :=
  [⟨pc,pc+4#64,sp,sp,[]⟩,⟨pc+4#64,pc+4#64+4#64,sp,sp,[]⟩]

def report (base sp : Address) := events (base + BitVec.ofNat 64 Block.encodeArgs.offset) sp

theorem observed (s : State) (pos : Located base .encodeArgs s) :
    Block.encodeArgs.trace s = report base (s.sp) := by
  unfold Located at pos
  rw [report,← pos,Block.trace,Block.code,encodeArgs_bytes]
  rfl

theorem checked (ctx : IndexMark.Context base b stk fixed s) (pos : Located base .encodeArgs s)
    :
    ctx.Checked (report base (s.sp)) (Block.encodeArgs.eval s) := by
  have obs := observed s pos
  rw [← obs]
  refine ctx.block pos ?_ ?_
  · rw [Block.eval,Block.code,encodeArgs_bytes];exact ctx.live
  rw [obs,report,events]
  intro e hit
  rcases List.mem_cons.mp hit with rfl|other
  · exact IndexMark.straight ctx.held _ (by decide +kernel) _ _
  obtain rfl := List.mem_singleton.mp other
  rw [BitVec.add_assoc,show 4#64 = BitVec.ofNat 64 4 from rfl,← BitVec.ofNat_add]
  exact IndexMark.straight ctx.held _ (by decide +kernel) _ _

theorem prepare (a : Active r x) (h : ToEncode base b q entries x.cpu) (tick : Nat) :
    ∃ y, Leg r tick x (record (report base r.top)) y ∧ EncoderArgs base b q entries y.cpu := by
  obtain ⟨_,site,setup⟩ := encode_call h.site h.dest h.result
  have ready : EncoderArgs base b q entries (Block.encodeArgs.eval x.cpu) := by
    refine ⟨h.transcript,site,setup.first,setup.second,?_⟩
    unfold DigestAt
    rw [Block.eval,Block.code,setup.unchanged]
    exact h.digest
  have run := checked a.context h.site
  obtain ⟨y,path,ok,same⟩ := a.execute tick run setup.stack
  rw [a.level] at path
  have held : HeldFrame r.start b x.cpu (Block.encodeArgs.eval x.cpu) := by
    refine HeldFrame.same b r.start setup.unchanged ?_
    rw [Block.eval,Block.code,encodeArgs_bytes];exact ⟨rfl,rfl,rfl,rfl⟩
  exact ⟨y,Leg.wrap path ok (held.trans (same.held r.entry)),same.encoderArgs ready⟩

#print axioms prepare
end EncoderArgs
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
