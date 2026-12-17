import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Active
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
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace observes_eq)
open Crypto.Poly1305.X86_64 (localAccesses)
open Crypto.X86_64 (DataByte)

inductive Restart where
  | index | proof | cell

namespace Restart

def block : Restart → Block
  | .index => .startIndex
  | .proof => .startProof
  | .cell => .startCell

def phase : Restart → Phase
  | .index => .index
  | .proof => .proof
  | .cell => .cell

def events (pc sp : Address) : Restart → Trace
  | .index => [(pc,startIndexOps[0],[])]
  | .proof => [(pc,startProofOps[0],[⟨true,sp+16#64,8⟩])]
  | .cell => [(pc,startCellOps[0],[⟨true,sp+16#64,8⟩])]

def report (d : Restart) (base sp : Address) : Trace :=
  d.events (base + BitVec.ofNat 64 d.block.offset) sp

theorem length (d : Restart) (base sp : Address) : (d.report base sp).length = 1 := by
  cases d <;> rfl

theorem observed (d : Restart) (pos : Located base d.block s) :
    d.block.trace s = d.report base (s.regs.get .rsp) := by
  unfold Located at pos
  rw [report,← pos]
  cases d <;> simp only [block,Block.trace,Block.code,startIndex_bytes,startProof_bytes,startCell_bytes] <;>
    simp (config := {decide := true}) [events,startIndexOps,startProofOps,startCellOps,parentTrace,
      observes_eq,localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes]

theorem grants (d : Restart) (ctx : IndexMark.Context base b stk fixed s)
    (work : Working s b q q.m) : Grants ctx.auth d.block.code s := by
  have write : Iteration.Writable ctx.auth (counter s) := by
    rintro p ⟨i,lt,rfl⟩
    change i < 8 at lt
    apply ctx.rights.write
    apply Or.inl
    apply ctx.inside
    change (locals s).Contains ((locals s).base + BitVec.ofNat 64 16 + BitVec.ofNat 64 i)
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact caller_region_contains_offset _ work.frame.valid _ (by change _ < 24;omega)
  cases d <;> simp only [block,Block.code,startIndex_bytes,startProof_bytes,startCell_bytes] <;>
    simp (config := {decide := true}) [Grants,startIndexOps,startProofOps,startCellOps,localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
      fromReg,Ea.addr,Ea.offset,Size.bytes] <;> exact write

theorem progress (d : Restart) (work : Working s b q q.m) (pos : Located base d.block s) :
    let u := d.block.eval s
    AtHead u b q d.phase 0 ∧ Located base (testBlock d.phase) u := by
  unfold Located at pos
  cases d with
  | index =>
    obtain ⟨head,pc⟩ := work.startIndex
    refine ⟨head,pc.trans ?_⟩
    rw [pos,BitVec.add_assoc]
    rfl
  | proof =>
    obtain ⟨head,pc⟩ := work.startProof
    refine ⟨head,pc.trans ?_⟩
    rw [pos,BitVec.add_assoc]
    rfl
  | cell =>
    obtain ⟨head,pc⟩ := work.startCell
    refine ⟨head,pc.trans ?_⟩
    rw [pos,BitVec.add_assoc]
    rfl

theorem checked (d : Restart) (ctx : IndexMark.Context base b stk fixed s)
    (pos : Located base d.block s) (work : Working s b q q.m) :
    ctx.Checked (d.report base (s.regs.get .rsp)) (d.block.eval s) := by
  rw [← d.observed pos]
  exact ctx.block pos (d.grants ctx work) (d.progress work pos).1.data.live

theorem effect (d : Restart) {root : Cpu}
    (a : EntryData root b q fixed) (level : s.regs.get .rsp = root.regs.get .rsp - 72#64)
    (live : s.ms = none) (platform : platformState (d.block.eval s) = platformState s) :
    (d.block.eval s).regs.get .rsp = s.regs.get .rsp ∧ HeldFrame root b s (d.block.eval s) := by
  cases d with
  | index =>
    obtain ⟨_,regs,mem,_,_⟩ := startIndex_effect s live
    refine ⟨?_,HeldFrame.same b root mem platform⟩
    change (execute startIndex s).regs.get .rsp = _
    rw [regs]
    rfl
  | proof =>
    rw [block,Block.eval,Block.code,startProof_effect s live] at platform ⊢
    exact ⟨rfl,HeldFrame.localWrite a 0 level rfl platform⟩
  | cell =>
    rw [block,Block.eval,Block.code,startCell_effect s live] at platform ⊢
    exact ⟨rfl,HeldFrame.localWrite a 0 level rfl platform⟩

theorem execute_reset (d : Restart) {x : Point} (a : Active r x) (tick : Nat)
    (work : Working x.cpu b q q.m) (pos : Located base d.block x.cpu) :
    ∃ y, Segment r tick x (d.report base r.top) y ∧ Active r y ∧
      HeldFrame r.start b x.cpu y.cpu ∧ AtHead y.cpu b q d.phase 0 ∧
      Located base (testBlock d.phase) y.cpu := by
  have h := d.checked a.context pos work
  obtain ⟨head,loc⟩ := d.progress work pos
  obtain ⟨level,held⟩ := d.effect r.entry a.level work.live h.path.keeps_platform
  obtain ⟨y,path,active,same⟩ := a.execute tick h level head.data.live
  rw [a.level] at path
  exact ⟨y,path,active,held.trans (same.held r.entry),
    same.head head (a.related level),same.pc.trans loc⟩

#print axioms checked
#print axioms execute_reset
end Restart
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
