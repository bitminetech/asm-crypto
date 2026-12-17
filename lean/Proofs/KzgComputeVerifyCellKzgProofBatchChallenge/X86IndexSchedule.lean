import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Coupled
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

namespace IndexMark

structure Context (base : Address) (b : Buffers) (stk : Region) (fixed : Region → Prop)
    (s : Cpu) where
  env : Environment (ownership b stk fixed)
  auth : Authority
  code : loaded x86Instructions base s
  text : CodeAuthority x86Instructions base auth
  rights : AccessRights b stk fixed auth
  scope : ScopedAuthority (ownership b stk fixed) auth
  inside : ∀ p, (locals s).Contains p → stk.Contains p
  held : ∀ j < byteLength x86Instructions, (ownership b stk fixed).protected (base + BitVec.ofNat 64 j)

variable {s t u w : Cpu} {b : Buffers} {q : Request} {base : Address}
  {stk : Region} {fixed : Region → Prop} {labels : List (IndexMark q)}
  {result : Option (Fin q.n)}

def terminal : Option (Fin q.n) → Block
  | none => .indicesArgs
  | some _ => .leave .badIndex

structure Finished (base : Address) (b : Buffers) (q : Request) (stk : Region)
    (fixed : Region → Prop) (s : Cpu) (result : Option (Fin q.n)) (w : Cpu) : Prop where
  work : Working w b q q.m
  site : Located base (terminal result) w
  stack : w.regs.get .rsp = s.regs.get .rsp
  held : ∀ p, (ownership b stk fixed).protected p → (byteView w.mem).cells p = (byteView s.mem).cells p

theorem EndAt.scheduled (done : EndAt base b q result u)
    (unchanged : Unchanged s u) (same : Coupled (ownership b stk fixed) u w) (inside : ∀ p, (locals s).Contains p → stk.Contains p) :
    Finished base b q stk fixed s result w := by
  have data : Working u b q q.m ∧ Located base (terminal result) u := by
    cases done with
    | success h pos => exact ⟨h.done.1,pos⟩
    | failure h pos => exact ⟨h,pos⟩
  have sub : ∀ p, (locals u).Contains p → stk.Contains p := by
    have eq : locals u = locals s := by rw [locals,locals,unchanged.stack]
    rw [eq]
    exact inside
  refine ⟨(same.working data.1 sub).1,same.pc.trans data.2,
    (same.regs .rsp).trans unchanged.stack,?_⟩
  intro p hit
  rw [same.cell p hit,unchanged.memory]

structure Run (ctx : Context base b stk fixed s) (tick : Nat) (es : Trace)
    (result : Option (Fin q.n)) (out : Cpu) : Prop where
  path : LinkedSchedule (mainFamily base) ctx.auth ctx.env tick s es out
  allowed : Allowed (ownership b stk fixed) es
  finished : Finished base b q stk fixed s result out
  bound : es.length ≤ (q.n * 3 + 1) * 32

theorem run (ctx : Context base b stk fixed s) (tick : Nat) (_valid : b.Valid q)
    (record : Recorded base b q s labels u) (done : EndAt base b q result u)
    (bound : labels.length ≤ q.n * 3 + 1) :
    ∃ w, Run ctx tick (labels.flatMap (publicEvents b base (s.regs.get .rsp))) result w := by
  obtain ⟨path,allowed,size⟩ :=
    record.replay ctx.code ctx.text ctx.rights ctx.scope ctx.inside
  obtain ⟨m,actual,kept,_⟩ := schedule ctx.env tick ctx.scope ctx.held path
  exact ⟨_,actual,allowed,done.scheduled record.1 (Coupled.of_kept _ m kept) ctx.inside,
    size.trans (Nat.mul_le_mul_right _ bound)⟩

theorem scheduled_pair (left : Context base b stk fixed s)
    (right : Context base b stk fixed t) (ta tb : Nat)
    (a : Start base b q 0 s) (d : Start base b q 0 t) (valid : BranchTargets base)
    (sp : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ u v es verdict, Scanned q.indexOK verdict ∧
      Run left ta es verdict u ∧ Run right tb es verdict v := by
  obtain ⟨p,r,labels,result,one,two,verdict,stop,finish,bound⟩ := pair valid a d
  obtain ⟨u,h⟩ := run left ta a.1.data.ready.toValid one stop bound
  obtain ⟨v,g⟩ := run right tb d.1.data.ready.toValid two finish bound
  rw [sp] at h
  exact ⟨u,v,_,result,verdict,h,g⟩

#print axioms EndAt.scheduled
#print axioms scheduled_pair
end IndexMark
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
