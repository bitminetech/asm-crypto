import Proofs.Secp256k1Verify.X86ScalarPair

namespace Crypto.Secp256k1.Verify.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Baseline (Authority)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad.ARM64 (Readable)

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
attribute [local irreducible] scalarEntry scalarSetup scalarEvents leafOut leafTrace PowerStart.trace
attribute [local irreducible] scalarStep initialCells quotient inverse

inductive ScalarRun (base : BitVec 64) (a : Authority)  :
    List (Fin 8) → Cpu → (Cell → Nat) → List Crypto.X86_64.Event → Cpu → Prop where
  | done {s v} : ScalarRun base a [] s v [] s
  | next {j rest s u t v first later} (p : ScalarPath base a j s v first u)
      (q : ScalarRun base a rest u (scalarStep v j) later t) :
      ScalarRun base a (j :: rest) s v (first ++ later) t

structure ScalarEnd (base : BitVec 64) (a : Authority) (s t : Cpu) (v : Cell → Nat) : Prop where
  cursor : ScalarCursor base a 8 t v
  stack : t.regs.get .rsp = s.regs.get .rsp
  direction : t.flags.df = s.flags.df
  valid : t.regs.get .rbp = s.regs.get .rbp
  winner : t.regs.get .r12 = s.regs.get .r12
  output : t.regs.get .rbx = s.regs.get .rbx
  counter : t.regs.get .r13 = s.regs.get .r13
  pool : t.regs.get .r15 = s.regs.get .r15
  update : BufferUpdate (byteView s.mem) (byteView t.mem) (s.regs.get .rsp) 920 576 192

variable {base a other n rest v w events} {s t u : Cpu} {j : Fin 8}

theorem ScalarEnd.prepend (p : ScalarPath base a j s v events u) (h : ScalarEnd base a u t w) :
    ScalarEnd base a s t w := by
  have out := p.result
  have keep := h.update
  rw [out.stack] at keep
  exact {
    cursor := h.cursor
    stack := h.stack.trans out.stack
    direction := h.direction.trans out.direction
    valid := h.valid.trans out.valid
    winner := h.winner.trans out.winner
    output := h.output.trans out.output
    counter := h.counter.trans out.counter
    pool := h.pool.trans out.pool
    update := scalar_update j out.update keep }

theorem ScalarCursor.sequence (order : ScalarOrder n rest)
    (h : ScalarCursor base a n s v) (g : ScalarCursor base other n t w)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (pool : s.regs.get .r15 = t.regs.get .r15) :
    ∃ u z events, ScalarRun base a rest s v events u ∧ ScalarRun base other rest t w events z ∧
      ScalarEnd base a s u (rest.foldl scalarStep v) ∧ ScalarEnd base other t z (rest.foldl scalarStep w) := by
  induction order generalizing s t v w with
  | done =>
    exact ⟨s,t,[],.done,.done,⟨h,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      ⟨h.context.data.shape.space,by decide,fun _ _ _ => rfl⟩⟩,⟨g,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      ⟨g.context.data.shape.space,by decide,fun _ _ _ => rfl⟩⟩⟩
  | next j tail ih =>
    obtain ⟨l,k,first,p,q⟩ := ScalarCursor.paired (j := j) h g stack pool
    obtain ⟨u,z,later,ps,qs,left,right⟩ := ih (h.advance p) (g.advance q)
      (p.result.stack.trans (stack.trans q.result.stack.symm))
      (p.result.pool.trans (pool.trans q.result.pool.symm))
    exact ⟨u,z,first ++ later,.next p ps,.next q qs,left.prepend p,right.prepend q⟩

theorem ScalarEnd.value {r z e old}
    (h : ScalarEnd base a s t ((List.finRange 8).foldl scalarStep (initialCells r z e old))) :
    (readLimbs (byteView t.mem) (t.regs.get .rsp + 672#64)).value = quotient e (inverse z) ∧
    (readLimbs (byteView t.mem) (t.regs.get .rsp + 704#64)).value = quotient r (inverse z) :=
  ⟨(h.cursor.state.read .u1).trans (scalar_result r z e old).1,
   (h.cursor.state.read .u2).trans (scalar_result r z e old).2⟩

end Crypto.Secp256k1.Verify.X86_64
