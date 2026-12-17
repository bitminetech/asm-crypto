import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVDigestReturn
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVEncodePair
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

structure EncoderArgs (base : Address) (b : Buffers) (q : Request) (entries : Array CellChallenge.Entry)
    (s : CPU) : Prop where
  transcript : Transcript b q entries
  pc : AtCall base .encode s
  input : s.reg 10#5 = b.field.base
  output : s.reg 11#5 = b.challenge
  digest : DigestAt b q entries s

theorem Coupled.encoderArgs (c : Coupled (ownership b stk fixed) s u)
    (h : EncoderArgs base b q entries s) : EncoderArgs base b q entries u :=
  ⟨h.transcript,c.pc.trans h.pc,(c.regs _).trans h.input,(c.regs _).trans h.output,
    c.digest h.transcript.ready h.digest⟩

namespace EncoderArgs

def events (pc _sp : Address) : Trace :=
  [[.fetch pc 4],[.fetch (pc+4#64) 2]]

def report (base sp : Address) := events (base + BitVec.ofNat 64 Block.encodeArgs.offset) sp

theorem observed (s : CPU) (pos : Located base .encodeArgs s) :
    Block.encodeArgs.trace s = report base (s.reg 2#5) := by
  unfold Located at pos
  rw [report,← pos,Block.trace,Block.code,encodeArgs_bytes]
  rfl

theorem checked (ctx : IndexMark.Context base b stk fixed s) (pos : Located base .encodeArgs s)
    :
    ctx.Checked (report base (s.reg 2#5)) (Block.encodeArgs.eval s) := by
  have obs := observed s pos
  rw [← obs]
  refine ctx.block pos ?_ ?_
  · rw [Block.code,encodeArgs_bytes]
    exact ⟨rfl,rfl,trivial⟩
  rw [obs,report,events]
  have len : 582 ≤ byteLength riscvInstructions + 2 := by decide +kernel
  have held := fun (i : Nat) (lt : i < 582) => ctx.held i (Nat.lt_of_lt_of_le lt len)
  intro e seen a hit
  rcases List.mem_cons.mp seen with rfl|other
  · obtain rfl := List.mem_singleton.mp hit
    exact IndexMark.fetch held _ 4 (by decide +kernel)
  obtain rfl := List.mem_singleton.mp other
  obtain rfl := List.mem_singleton.mp hit
  rw [BitVec.add_assoc,show 4#64 = BitVec.ofNat 64 4 from rfl,← BitVec.ofNat_add]
  exact IndexMark.fetch held _ 2 (by decide +kernel)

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
    rw [Block.eval,Block.code,encodeArgs_bytes]
    simp (config := {decide := true}) [encodeArgsOps,Crypto.Kzg.FrInverse.RISCV64.run,Crypto.X25519.Invert.RISCV64.scalar,Op.step,
      Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.scalar,
      Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
      reg_advance,reg_put]
  exact ⟨y,Leg.wrap path ok (held.trans (same.held r.entry)),same.encoderArgs ready⟩

#print axioms prepare
end EncoderArgs
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
