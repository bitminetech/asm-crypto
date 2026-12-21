import Proofs.KzgBatchImages.IndexFlow
import Proofs.KzgBatchImages.RISCVIndex
import Proofs.KzgBatchImages.RISCVCellCalls
import Proofs.KzgBatchImages.RISCVReturn

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 6400000
namespace Crypto.Kzg.BatchImages.IndexCheck.RISCV64

open Crypto.Baseline (Address)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64.Calls (calls bytes)
open Crypto.Kzg.VerifyBlobKzgProofBatch (ListBuffer)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64 (CPU Instruction)
open Crypto.Poly1305.RISCV64 (Op execute ScheduledExecution frameSlotAddress)
open Crypto.AES128CTR.RISCV64 (decodeChunk observations)
open Crypto.BlsXmd.RISCV64 (br ins lift)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.Kzg.BatchImages.RISCV64 (leave leave_effect locals)

open Request (ifVerify)

def site (q : Request) : CellRoutine.Call :=
  (ifVerify q 118 106,"crypto_kzg_check_cell_indices",ifVerify q (-784) (-13312))

theorem dispatch (q : Request) (root : Address) :
    site q ∈ calls q.routine ∧ CellRoutine.target (site q) root = target q root ∧
    CellRoutine.link 4 (site q) root = resume q root := by
  cases q <;> exact ⟨List.mem_cons_self,by simp [site,ifVerify,target,CellRoutine.target,BitVec.sub_eq_add_neg],rfl⟩

def test (q : Request) := [br .ne 10 0 (ifVerify q 1214 994)]
abbrev lower := Crypto.AES128CTR.RISCV64.Op.core

theorem linked (q : Request) :
    let code := bytes q.routine
    let i : Nat := ifVerify q 44 40
    let j : Nat := ifVerify q 450 359
    byteLength (code.take i) = ifVerify q 122 110 ∧
    ((code.drop i).take 1).mapM decodeChunk = some ((test q).map lower) ∧
    byteLength (code.take j) = ifVerify q 1336 1104 ∧
    ((code.drop j).take (ifVerify q 15 15)).mapM decodeChunk =
      some ((leave q.wrapper).map lower) := by
  cases q <;> simp only [test,ifVerify,Request.routine,Request.wrapper] <;> decide +kernel

theorem gate (q : Request) (s : CPU) :
    execute (test q) s = {s with pc := s.pc + if s.reg 10 = 0 then 4#64 else ifVerify q 1214 994} := by
  by_cases h : s.regs[10] = 0#64
  all_goals simp (config := {decide := true}) [execute,test,br,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,Crypto.RISCV64.Branch.taken,CPU.reg,CPU.advance,h]

theorem gate_log (q : Request) (s : CPU) :
    observations ((test q).map lower) s = [[.fetch s.pc 4]] := rfl

theorem route {q : Request} {root : Address} {s : CPU}
    (pc : s.pc = resume q root) (rc : q.Result (s.reg 10)) :
    let t := execute (test q) s
    (t.pc = root + ifVerify q 126 114 ∧ q.Continue) ∨
    (t.pc = root + ifVerify q 1336 1104 ∧ q.Reject ∧ s.reg 10 = 16) := by
  dsimp only
  rw [gate q s]
  rcases rc with ⟨ok,go⟩ | ⟨bad,fail,_⟩
  · refine .inl ⟨?_,go⟩
    rw [ok,if_pos rfl,pc]
    cases q <;> simp [resume,ifVerify,BitVec.add_assoc]
  · refine .inr ⟨?_,fail,bad⟩
    rw [bad,if_neg (by decide),pc]
    cases q <;> simp [resume,ifVerify,BitVec.add_assoc]

theorem trace_eq {q r : Request} (same : q.Same r) (b : ListBuffer) (root : Address) :
    trace b q root = trace b r root := by
  obtain ⟨kind,eq⟩ := same
  cases q <;> cases r <;> simp only [Request.routine] at kind <;> try contradiction
  all_goals simp only [trace,target,data,eq]

theorem Entry.paired {b : ListBuffer} {q r : Request} {root sp : Address} {s t : CPU}
    (a : Entry b q root sp s) (d : Entry b r root sp t) (same : q.Same r)
    (left : Crypto.KzgCellIndices.RISCV64.SailEnvironment a.call) (right : Crypto.KzgCellIndices.RISCV64.SailEnvironment d.call) :
    ∃ u w ma mb events, ScheduledExecution Crypto.KzgCellIndices.RISCV64.instructions (target q root) left.legacy.schedule 0
        s (Crypto.KzgCellIndices.RISCV64.invocationOps s) events u ∧
      ScheduledExecution Crypto.KzgCellIndices.RISCV64.instructions (target r root) right.legacy.schedule 0
        t (Crypto.KzgCellIndices.RISCV64.invocationOps t) events w ∧
      Crypto.KzgCellIndices.RISCV64.sailTransfer.execution (call := a.call) left events u ma ∧
      Crypto.KzgCellIndices.RISCV64.sailTransfer.execution (call := d.call) right events w mb ∧
      events.length ≤ 5 * q.indices.length + 5 ∧ u.pc = resume q root ∧ w.pc = resume r root ∧
      q.Result (u.reg 10) ∧ r.Result (w.reg 10) ∧ u.reg 10 = w.reg 10 := by
  obtain ⟨u,ma,pa,sa,bound,_,pc,rc,_⟩ := a.sail left
  obtain ⟨w,mb,pd,sd,_,_,pc',rc',_⟩ := d.sail right
  rw [← trace_eq same b root] at pd sd
  exact ⟨u,w,ma,mb,_,pa,pd,sa,sd,bound,pc,pc',rc,rc',rc.same rc' same⟩

theorem returned {q : Request} {root : Address} {s : CPU}
    (pc : s.pc = resume q root) (rc : q.Result (s.reg 10)) (bad : s.reg 10 ≠ 0) :
    let u := execute (test q) s
    let t := execute (leave q.wrapper) u
    u.pc = root + ifVerify q 1336 1104 ∧ q.Reject ∧
    t.reg 10 = 16 ∧ t.reg 2 = s.reg 2 + BitVec.ofNat 64 (locals q.wrapper + 112) ∧
    t.pc = s.mem.read64 (s.reg 2 + BitVec.ofNat 64 (locals q.wrapper)) &&& ~~~(1#64) ∧
    t.mem = s.mem ∧ ∀ slot ∈ frameSlots, t.reg slot.register =
      s.mem.read64 (frameSlotAddress (locals q.wrapper) s slot) := by
  have reject : ¬ q.Continue := by
    intro cont
    exact (bad (rc.same (q := q) (r := q) (.inl ⟨rfl,cont⟩) ⟨rfl,rfl⟩))
  obtain ⟨dest,fail,code⟩ := (route pc rc).resolve_left (fun h => reject h.2)
  refine ⟨dest,fail,?_⟩
  rw [gate q s]
  obtain ⟨value,rest⟩ := leave_effect q.wrapper
    ({s with pc := s.pc + if s.reg 10 = 0 then 4#64 else ifVerify q 1214 994})
  exact ⟨value.trans code,rest⟩

#print axioms returned
#print axioms Entry.paired
#print axioms dispatch
#print axioms linked
#print axioms gate_log
#print axioms route
#print axioms trace_eq
end Crypto.Kzg.BatchImages.IndexCheck.RISCV64
