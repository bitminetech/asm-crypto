import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86DigestReturn
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86EncodePair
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
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace observes_eq)
open Crypto.Poly1305.X86_64 (localAccesses)


structure EncoderArgs (base : Address) (b : Buffers) (q : Request) (entries : Array CellChallenge.Entry)
    (s : Cpu) : Prop where
  transcript : Transcript b q entries
  pc : AtCall base .encode s
  input : s.regs.get .rdi = b.field.base
  output : s.regs.get .rsi = b.challenge
  digest : DigestAt b q entries s

theorem Coupled.encoderArgs (c : Coupled (ownership b stk fixed) s u)
    (h : EncoderArgs base b q entries s) : EncoderArgs base b q entries u :=
  ⟨h.transcript,c.pc.trans h.pc,(c.regs _).trans h.input,(c.regs _).trans h.output,
    c.digest h.transcript.ready h.digest⟩

namespace EncoderArgs

def events (pc sp : Address) : Trace :=
  [(pc,encodeArgsOps[0],[⟨false,sp+80#64,8⟩]),(pc+5#64,encodeArgsOps[1],[])]

def report (base sp : Address) := events (base + BitVec.ofNat 64 Block.encodeArgs.offset) sp

theorem observed (s : Cpu) (pos : Located base .encodeArgs s) (live : s.ms = none) :
    Block.encodeArgs.trace s = report base (s.regs.get .rsp) := by
  unfold Located at pos
  rw [report,← pos,Block.trace,Block.code,encodeArgs_bytes]
  simp only [events,encodeArgsOps,parentTrace,observes_eq]
  simp (config := {decide := true}) [localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,step,Cpu.stopped,live,
    Cpu.readOperand,Cpu.writeOperand,Cpu.setRip,Ea.addr,Ea.offset,Size.bytes]


theorem checked (a : Active r x) (h : ToEncode base b q entries x.cpu) :
    a.context.Checked (report base (x.cpu.regs.get .rsp)) (Block.encodeArgs.eval x.cpu) := by
  have obs := observed x.cpu h.site a.live
  rw [← obs]
  refine a.context.block h.site ?_ (encode_call h.site a.live h.dest h.result).2.2.live
  have grant := a.context.rights.word (r.entry.regions.constantsValid _ r.entry.arg)
    (fun p hit => .inl (.inr ⟨_,r.entry.arg,hit⟩)) 0 (Nat.le_refl _)
  have ptr : x.cpu.regs.get .rsp + 80#64 = (resultSlot r.start).base := by
    rw [a.level,Runtime.top,resultSlot];dsimp;bv_omega
  rw [Block.code,encodeArgs_bytes]
  simp (config := {decide := true}) [Grants,encodeArgsOps,localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
    fromReg,Ea.addr,Ea.offset,Size.bytes]
  rw [ptr]
  simpa only [BitVec.ofNat_eq_ofNat,BitVec.add_zero] using grant

theorem prepare (a : Active r x) (h : ToEncode base b q entries x.cpu) (tick : Nat) :
    ∃ y, Leg r tick x (record (report base r.top)) y ∧ EncoderArgs base b q entries y.cpu := by
  obtain ⟨_,site,setup⟩ := encode_call h.site a.live h.dest h.result
  have ready : EncoderArgs base b q entries (Block.encodeArgs.eval x.cpu) := by
    refine ⟨h.transcript,site,setup.first,setup.second,?_⟩
    unfold DigestAt
    rw [Block.eval,Block.code,setup.unchanged]
    exact h.digest
  have run := checked a h
  obtain ⟨y,path,ok,same⟩ := a.execute tick run setup.stack setup.live
  rw [a.level] at path
  have held : HeldFrame r.start b x.cpu (Block.encodeArgs.eval x.cpu) := by
    refine HeldFrame.same b r.start setup.unchanged ?_
    exact run.path.keeps_platform
  exact ⟨y,Leg.wrap path ok (held.trans (same.held r.entry)),same.encoderArgs ready⟩

#print axioms prepare
end EncoderArgs
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
