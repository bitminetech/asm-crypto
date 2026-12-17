import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Restart
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86IndexBoth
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
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace observes_eq)
open Crypto.Poly1305.X86_64 (localAccesses)

structure IndexArgs (base : Address) (b : Buffers) (q : Request) (s : Cpu) : Prop where
  work : Working s b q q.m
  pc : AtCall base .indices s
  input : s.regs.get .rdi = b.cellIndices.data
  count : s.regs.get .rsi = s.regs.get .rsp + 8#64

theorem Coupled.indexArgs (c : Coupled (ownership b stk fixed) s u)
    (h : IndexArgs base b q s) (sub : ∀ p, (locals s).Contains p → stk.Contains p) :
    IndexArgs base b q u := by
  refine ⟨(c.working h.work sub).1,c.pc.trans h.pc,(c.regs _).trans h.input,?_⟩
  rw [c.regs,c.regs,h.count]

namespace IndexArgs

def events (pc _sp : Address) : Trace :=
  [(pc,indicesArgsOps[0],[]),(pc+3#64,indicesArgsOps[1],[])]

def report (base sp : Address) := events (base + BitVec.ofNat 64 Block.indicesArgs.offset) sp

theorem observed (s : Cpu) (pos : Located base .indicesArgs s) (live : s.ms = none) :
    Block.indicesArgs.trace s = report base (s.regs.get .rsp) := by
  unfold Located at pos
  rw [report,← pos,Block.trace,Block.code,indicesArgs_bytes]
  simp only [events,indicesArgsOps,parentTrace,observes_eq]
  simp (config := {decide := true}) [localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,step,Cpu.stopped,live,
    Cpu.readOperand,Cpu.writeOperand,Cpu.setRip]

theorem checked (ctx : IndexMark.Context base b stk fixed s) (pos : Located base .indicesArgs s)
    (work : Working s b q q.m) :
    ctx.Checked (report base (s.regs.get .rsp)) (Block.indicesArgs.eval s) := by
  have obs := observed s pos work.live
  rw [← obs]
  refine ctx.block pos ?_ (work.indices_args pos).2.2.2.live
  rw [Block.code,indicesArgs_bytes]
  simp (config := {decide := true}) [Grants,indicesArgsOps,localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess]

theorem prepare (a : Active r x) (work : Working x.cpu b q q.m)
    (loc : Located base .indicesArgs x.cpu) (tick : Nat) :
    ∃ y, Segment r tick x (report base r.top) y ∧ Active r y ∧
      HeldFrame r.start b x.cpu y.cpu ∧ IndexArgs base b q y.cpu := by
  obtain ⟨_,site,setup,data⟩ := work.indices_args loc
  have ready : IndexArgs base b q (Block.indicesArgs.eval x.cpu) :=
    ⟨data,site,setup.first,by rw [Block.eval,Block.code,setup.second,setup.stack]⟩
  have run := checked a.context loc work
  obtain ⟨y,path,ok,same⟩ := a.execute tick run setup.stack data.live
  rw [a.level] at path
  have held : HeldFrame r.start b x.cpu (Block.indicesArgs.eval x.cpu) := by
    refine HeldFrame.same b r.start setup.unchanged ?_
    exact run.path.keeps_platform
  exact ⟨y,path,ok,held.trans (same.held r.entry),
    same.indexArgs ready (a.related setup.stack)⟩

#print axioms prepare
end IndexArgs
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
