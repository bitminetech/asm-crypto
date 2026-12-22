import Proofs.Secp256k1Sign.X86ScalarPair

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Baseline (Authority)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad.ARM64 (Readable)

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
attribute [local irreducible] scalarEntry scalarSetup scalarEvents leafOut leafTrace PowerStart.trace
attribute [local irreducible] scalarStep initialCells scalarCalls

inductive ScalarRun (os : SignImage.X86_64.System) (base : BitVec 64) (a : Authority)  :
    List (Fin 9) → Cpu → (Cell → Nat) → List Crypto.X86_64.Event → Cpu → Prop where
  | done {s v} : ScalarRun os base a [] s v [] s
  | next {j rest s u t v first later} (p : ScalarPath os base a j s v first u)
      (q : ScalarRun os base a rest u (scalarStep v j) later t) :
      ScalarRun os base a (j :: rest) s v (first ++ later) t

structure ScalarEnd (os : SignImage.X86_64.System) (base : BitVec 64) (a : Authority) (s t : Cpu) (v : Cell → Nat) : Prop where
  cursor : ScalarCursor os base a 9 t v
  stack : t.regs.get .rsp = s.regs.get .rsp
  direction : t.flags.df = s.flags.df
  valid : t.regs.get .rbp = s.regs.get .rbp
  winner : t.regs.get .r12 = s.regs.get .r12
  output : t.regs.get .r14 = s.regs.get .r14
  counter : t.regs.get .r13 = s.regs.get .r13
  pool : t.regs.get .r15 = s.regs.get .r15
  update : BufferUpdate (byteView s.mem) (byteView t.mem) (s.regs.get .rsp) 920 808 128

variable {os base a other n rest v w events} {s t u : Cpu} {j : Fin 9}

theorem ScalarEnd.prepend (p : ScalarPath os base a j s v events u) (h : ScalarEnd os base a u t w) :
    ScalarEnd os base a s t w := by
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
    (h : ScalarCursor os base a n s v) (g : ScalarCursor os base other n t w)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (pool : s.regs.get .r15 = t.regs.get .r15) :
    ∃ u z events, ScalarRun os base a rest s v events u ∧ ScalarRun os base other rest t w events z ∧
      ScalarEnd os base a s u (rest.foldl scalarStep v) ∧ ScalarEnd os base other t z (rest.foldl scalarStep w) := by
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

theorem ScalarEnd.value {r d e k old}
    (h : ScalarEnd os base a s t ((List.finRange 9).foldl scalarStep (initialCells r d e k old))) :
    (readLimbs (byteView t.mem) (t.regs.get .rsp + 808#64)).value = scalarCalls r d e k :=
  (h.cursor.state.read .s).trans (scalar_result r d e k old)

end Crypto.Secp256k1.Sign.X86_64
