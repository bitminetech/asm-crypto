import Proofs.KzgBatchImages.IndexFlow
import Proofs.KzgBatchImages.X86Index
import Proofs.KzgBatchImages.X86CellCalls
import Proofs.KzgBatchImages.X86Return
import Proofs.BlsAggregate.X86Gate
import Proofs.KzgBatchImages.X86Observations

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 6400000
namespace Crypto.Kzg.BatchImages.IndexCheck.X86_64

open Crypto.Baseline (Address)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64.Calls (calls bytes)
open Crypto.Kzg.VerifyBlobKzgProofBatch (ListBuffer)
open Crypto.Keccak256 (byteLength)
open X86
open Crypto.BlsAggregate.X86_64 (parse_test parseTested)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (ScheduledExecution observations)
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk leave leave_effect record locals)

open Request (ifVerify)

def site (q : Request) : CellRoutine.Call :=
  (ifVerify q 139 126,"crypto_kzg_check_cell_indices",ifVerify q (-656) (-3104))

theorem dispatch (adx : Bool) (q : Request) (root : Address) :
    site q ∈ calls adx q.routine ∧ CellRoutine.target (site q) root = target q root ∧
    CellRoutine.link 5 (site q) root = resume q root := by
  cases adx <;> cases q <;> exact ⟨List.mem_cons_self,by simp [site,ifVerify,target,CellRoutine.target,BitVec.sub_eq_add_neg],rfl⟩

def test (q : Request) : List Instr :=
  [⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩,⟨.jcc .ne (ifVerify q 2174 1199),6⟩]

theorem linked (adx : Bool) (q : Request) :
    let code := bytes adx q.routine
    let i : Nat := ifVerify q 38 34
    let j : Nat := ifVerify q 460 277
    byteLength (code.take i) = ifVerify q 144 131 ∧
    ((code.drop i).take 2).mapM decodeChunk = some (test q) ∧
    byteLength (code.take j) = ifVerify q 2327 1339 ∧
    ((code.drop j).take (ifVerify q 8 8)).mapM decodeChunk =
      some (leave q.wrapper) := by
  cases adx <;> cases q <;> simp only [test,ifVerify,Request.routine,Request.wrapper] <;> decide +kernel

theorem gate (q : Request) (s : Cpu) (live : s.ms = none)
    (can : canonical (s.rip + ifVerify q 2183 1208) = true) :
    execute (test q) s = {parseTested s with
      rip := s.rip + if s.regs.get .rax = 0 then 9#64 else ifVerify q 2183 1208} := by
  have cond : Cc.ne.eval (parseTested s).flags = !(s.regs.get .rax == 0#64) := by
    simp [parseTested,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc_q]
  simp only [test,execute,List.foldl_cons,List.foldl_nil,parse_test _ live]
  rw [step_jcc _ _ (by exact live) (fun _ => by
    simp only [parseTested,BitVec.add_assoc]
    cases q <;> exact can),cond]
  cases q <;> by_cases h : s.regs.get .rax = 0#64 <;>
    simp [ifVerify,parseTested,BitVec.add_assoc,h]

theorem gate_log (q : Request) (s : Cpu) (live : s.ms = none) :
    observations (test q) s = record s.rip (test q) [[],[]] := by
  simp only [test,observations,record,parse_test _ live]
  rfl

theorem route {q : Request} {root : Address} {s : Cpu}
    (pc : s.rip = resume q root) (rc : q.Result (s.regs.get .rax))
    (live : s.ms = none) (can : canonical (s.rip + ifVerify q 2183 1208) = true) :
    let t := execute (test q) s
    (t.rip = root + ifVerify q 153 140 ∧ q.Continue) ∨
    (t.rip = root + ifVerify q 2327 1339 ∧ q.Reject ∧ s.regs.get .rax = 16) := by
  dsimp only
  rw [gate q s live can]
  rcases rc with ⟨ok,go⟩ | ⟨bad,fail,_⟩
  · refine .inl ⟨?_,go⟩
    rw [ok,if_pos rfl,pc]
    cases q <;> simp [resume,ifVerify,BitVec.add_assoc]
  · refine .inr ⟨?_,fail,bad⟩
    rw [bad,if_neg (by decide),pc]
    cases q <;> simp [resume,ifVerify,BitVec.add_assoc]

theorem trace_eq {q r : Request} (same : q.Same r) (b : ListBuffer) (root sp : Address) :
    trace b q root sp = trace b r root sp := by
  obtain ⟨kind,eq⟩ := same
  cases q <;> cases r <;> simp only [Request.routine] at kind <;> try contradiction
  all_goals simp only [trace,target,data,displacement,eq]

theorem Entry.paired {b : ListBuffer} {q r : Request} {root sp : Address} {s t : Cpu}
    (a : Entry b q root sp s) (d : Entry b r root sp t) (same : q.Same r)
    (left : a.call.Environment) (right : d.call.Environment) :
    ∃ u w events, ScheduledExecution Crypto.KzgCellIndices.X86_64.instructions (target q root)
        a.authority left 0 s events u ∧
      ScheduledExecution Crypto.KzgCellIndices.X86_64.instructions (target r root)
        d.authority right 0 t events w ∧
      events.length ≤ 5 * q.indices.length + 5 ∧ u.rip = resume q root ∧ w.rip = resume r root ∧
      q.Result (u.regs.get .rax) ∧ r.Result (w.regs.get .rax) ∧ u.regs.get .rax = w.regs.get .rax := by
  obtain ⟨_,u,_,pa,bound,_,pc,rc,_⟩ := a.run left
  obtain ⟨_,w,_,pd,_,_,pc',rc',_⟩ := d.run right
  rw [← trace_eq same b root sp] at pd
  exact ⟨u,w,_,pa,pd,bound,pc,pc',rc,rc',rc.same rc' same⟩

theorem returned {q : Request} {root : Address} {s : Cpu}
    (pc : s.rip = resume q root) (rc : q.Result (s.regs.get .rax)) (bad : s.regs.get .rax ≠ 0)
    (live : s.ms = none) (can : canonical (s.rip + ifVerify q 2183 1208) = true)
    (link : canonical (s.mem.readSize .q (s.regs.get .rsp + locals q.wrapper + 48#64)) = true) :
    let u := execute (test q) s
    let t := execute (leave q.wrapper) u
    u.rip = root + ifVerify q 2327 1339 ∧ q.Reject ∧
    t.regs.get .rax = 16 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧
    t.regs.get .rsp = s.regs.get .rsp + locals q.wrapper + 56#64 ∧
    t.rip = s.mem.readSize .q (s.regs.get .rsp + locals q.wrapper + 48#64) ∧ t.mem = s.mem ∧
    ∀ i : Fin 6, t.regs.get (Crypto.X86_64.savedReg i) =
      s.mem.readSize .q (s.regs.get .rsp + locals q.wrapper + BitVec.ofNat 64 (8 * (5 - i.val))) := by
  have reject : ¬ q.Continue := by
    intro cont
    exact (bad (rc.same (q := q) (r := q) (.inl ⟨rfl,cont⟩) ⟨rfl,rfl⟩))
  obtain ⟨dest,fail,code⟩ := (route pc rc live can).resolve_left (fun h => reject h.2)
  refine ⟨dest,fail,?_⟩
  rw [gate q s live can]
  obtain ⟨value,rest⟩ := leave_effect q.wrapper
    ({parseTested s with rip := s.rip + if s.regs.get .rax = 0 then 9#64 else ifVerify q 2183 1208}) live link
  exact ⟨value.trans code,rest⟩

#print axioms returned
#print axioms Entry.paired
#print axioms dispatch
#print axioms linked
#print axioms gate_log
#print axioms route
#print axioms trace_eq
end Crypto.Kzg.BatchImages.IndexCheck.X86_64
