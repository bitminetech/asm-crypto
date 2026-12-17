import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMCoupled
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

namespace IndexMark

structure Context (base : Address) (b : Buffers) (stk : Region) (fixed : Region → Prop)
    (s : State) where
  env : BorrowEnvironment (ownership b stk fixed) (fun _ => True)
  live : s.status = .Running
  code : (imageAt base .wrapper).CodeLoaded s.mem
  rights : AccessRights b stk fixed s
  held : ∀ j < 624, (ownership b stk fixed).protected (base + BitVec.ofNat 64 j)

variable {s t u w : State} {b : Buffers} {q : Request} {base : Address}
  {stk : Region} {fixed : Region → Prop} {labels : List (IndexMark q)}
  {result : Option (Fin q.n)}

def terminal : Option (Fin q.n) → Block
  | none => .indicesArgs
  | some _ => .leave .badIndex

structure Finished (base : Address) (b : Buffers) (q : Request) (stk : Region)
    (fixed : Region → Prop) (s : State) (result : Option (Fin q.n)) (w : State) : Prop where
  work : Working w b q q.m
  site : Located base (terminal result) w
  stack : w.sp = s.sp
  held : ∀ p, (ownership b stk fixed).protected p → w.mem.cells p = s.mem.cells p
  live : w.status = s.status
  fixedCPU : FixedCPU s w

theorem EndAt.scheduled (done : EndAt base b q result u)
    (unchanged : Unchanged s u) (same : Coupled (ownership b stk fixed) u w) :
    Finished base b q stk fixed s result w := by
  have data : Working u b q q.m ∧ Located base (terminal result) u := by
    cases done with
    | success h pos => exact ⟨h.done.1,pos⟩
    | failure h pos => exact ⟨h,pos⟩
  refine ⟨(same.working data.1).1,same.pc.trans data.2,
    same.stack.trans unchanged.stack,?_,same.status.trans unchanged.status,unchanged.fixed.trans same.fixed⟩
  intro p hit
  rw [same.cell p hit,unchanged.memory]

structure Run (ctx : Context base b stk fixed s) (tick : Nat) (es : Trace)
    (result : Option (Fin q.n)) (out : State) : Prop where
  path : LinkedSchedule (imageAt base) ctx.env tick s es out
  allowed : Allowed (ownership b stk fixed) es
  finished : Finished base b q stk fixed s result out
  bound : es.length ≤ (q.n * 3 + 1) * 32

theorem run (ctx : Context base b stk fixed s) (tick : Nat) (valid : b.Valid q)
    (record : Recorded base b q s labels u) (done : EndAt base b q result u)
    (bound : labels.length ≤ q.n * 3 + 1) :
    ∃ w, Run ctx tick (labels.flatMap (publicEvents b base (s.sp))) result w := by
  obtain ⟨path,allowed,size⟩ := record.replay valid ctx.live ctx.code ctx.rights ctx.held
  obtain ⟨w,actual,proj,cells⟩ := schedule ctx.env tick path allowed
  exact ⟨w,actual,allowed,done.scheduled record.1 (Coupled.of_projection proj cells),
    size.trans (Nat.mul_le_mul_right _ bound)⟩

theorem scheduled_pair (left : Context base b stk fixed s)
    (right : Context base b stk fixed t) (ta tb : Nat)
    (a : Start base b q 0 s) (d : Start base b q 0 t)
    (sp : s.sp = t.sp) :
    ∃ u v es verdict, Scanned q.indexOK verdict ∧
      Run left ta es verdict u ∧ Run right tb es verdict v := by
  obtain ⟨p,r,labels,result,one,two,verdict,stop,finish,bound⟩ := pair a d
  obtain ⟨u,h⟩ := run left ta a.1.data.ready.toValid one stop bound
  obtain ⟨v,g⟩ := run right tb d.1.data.ready.toValid two finish bound
  rw [sp] at h
  exact ⟨u,v,_,result,verdict,h,g⟩

#print axioms EndAt.scheduled
#print axioms scheduled_pair
end IndexMark
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
