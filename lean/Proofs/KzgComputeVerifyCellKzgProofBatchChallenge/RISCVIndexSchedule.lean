import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVCoupled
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

namespace IndexMark

structure Context (base : Address) (b : Buffers) (stk : Region) (fixed : Region → Prop)
    (s : CPU) where
  env : MemorySchedule (ownership b stk fixed).protected
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine s
  code : Loaded (images base) s.mem
  place : ChunkCodePlacement riscvInstructions base s.mem
  exec : CodeGrants riscvInstructions base s
  rights : AccessRights b stk fixed s
  held : ∀ j < byteLength riscvInstructions + 2,
    (ownership b stk fixed).protected (base + BitVec.ofNat 64 j)
  ram : ∀ p, (ownership b stk fixed).protected p → RAMWindow p 1

variable {s t u w : CPU} {b : Buffers} {q : Request} {base : Address}
  {stk : Region} {fixed : Region → Prop} {labels : List (IndexMark q)}
  {result : Option (Fin q.n)}

def terminal : Option (Fin q.n) → Block
  | none => .indicesArgs
  | some _ => .leave .badIndex

structure Finished (base : Address) (b : Buffers) (q : Request) (stk : Region)
    (fixed : Region → Prop) (s : CPU) (result : Option (Fin q.n)) (w : CPU) : Prop where
  work : Working w b q q.m
  site : Located base (terminal result) w
  stack : w.reg 2#5 = s.reg 2#5
  held : ∀ p, (ownership b stk fixed).protected p → w.mem.cells p = s.mem.cells p
  gp : w.reg 3#5 = s.reg 3#5
  tp : w.reg 4#5 = s.reg 4#5

theorem EndAt.scheduled (done : EndAt base b q result u)
    (unchanged : Unchanged s u) (same : Coupled (ownership b stk fixed) u w) :
    Finished base b q stk fixed s result w := by
  have data : Working u b q q.m ∧ Located base (terminal result) u := by
    cases done with
    | success h pos => exact ⟨h.done.1,pos⟩
    | failure h pos => exact ⟨h,pos⟩
  refine ⟨(same.working data.1).1,same.pc.trans data.2,
    (same.regs 2#5).trans unchanged.stack,?_,
    (same.regs 3#5).trans unchanged.gp,(same.regs 4#5).trans unchanged.tp⟩
  intro p hit
  rw [same.cell p hit,unchanged.memory]

structure Run (ctx : Context base b stk fixed s) (tick : Nat) (es : Trace)
    (result : Option (Fin q.n)) (out : CPU) : Prop where
  path : ∃ last, SailWrapper ctx.env tick ctx.machine s es last out ∧
    StateAgrees last out ∧ SystemRegistersAgree ctx.machine last
  allowed : Allowed (ownership b stk fixed) es
  finished : Finished base b q stk fixed s result out
  bound : es.length ≤ (q.n * 3 + 1) * 32

theorem run (ctx : Context base b stk fixed s) (tick : Nat) (valid : b.Valid q)
    (record : Recorded base b q s labels u) (done : EndAt base b q result u)
    (bound : labels.length ≤ q.n * 3 + 1) :
    ∃ w, Run ctx tick (labels.flatMap (publicEvents b base (s.reg 2#5))) result w := by
  have len : 582 ≤ byteLength riscvInstructions + 2 := by decide +kernel
  obtain ⟨path,allowed,size⟩ := record.replay valid ctx.code ctx.exec ctx.rights
    (fun j lt => ctx.held j (Nat.lt_of_lt_of_le lt len))
  obtain ⟨last,w,actual,state,system,agree⟩ :=
    schedule ctx.env tick ctx.code ctx.place ctx.held ctx.ram path allowed ctx.board ctx.initial
  exact ⟨w,⟨last,actual,state,system⟩,allowed,done.scheduled record.1 (Coupled.of_agreement agree),
    size.trans (Nat.mul_le_mul_right _ bound)⟩

theorem scheduled_pair (left : Context base b stk fixed s)
    (right : Context base b stk fixed t) (ta tb : Nat)
    (a : Start base b q 0 s) (d : Start base b q 0 t)
    (sp : s.reg 2#5 = t.reg 2#5) :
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
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
