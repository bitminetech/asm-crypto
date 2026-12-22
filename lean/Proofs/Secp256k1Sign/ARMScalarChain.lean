import Proofs.Secp256k1Sign.ARMScalarPair

namespace Crypto.Secp256k1.Sign.ARM64
open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad.ARM64 (Readable)

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
attribute [local irreducible] scalarEntry scalarSetup scalarEvents leafOut leafTrace PowerStart.trace
attribute [local irreducible] scalarStep initialCells scalarCalls

inductive ScalarRun (os : SignImage.ARM64.System) (base : BitVec 64)  :
    List (Fin 9) → State → (Cell → Nat) → List Crypto.ARM64.Imported.InstructionObservation → State → Prop where
  | done {s v} : ScalarRun os base [] s v [] s
  | next {j rest s u t v first later} (p : ScalarPath os base j s v first u)
      (q : ScalarRun os base rest u (scalarStep v j) later t) :
      ScalarRun os base (j :: rest) s v (first ++ later) t

structure ScalarEnd (os : SignImage.ARM64.System) (base : BitVec 64) (s t : State) (v : Cell → Nat) : Prop where
  cursor : ScalarCursor os base 9 t v
  stack : t.sp = s.sp
  valid : t.readReg64 .x22 = s.readReg64 .x22
  winner : t.readReg64 .x23 = s.readReg64 .x23
  output : t.readReg64 .x21 = s.readReg64 .x21
  counter : t.readReg64 .x24 = s.readReg64 .x24
  pool : t.readReg64 .x26 = s.readReg64 .x26
  platform : t.readReg64 .x18 = s.readReg64 .x18
  update : BufferUpdate s.mem t.mem (s.sp) 928 808 128

variable {os base n rest v w events} {s t u : State} {j : Fin 9}

theorem ScalarEnd.prepend (p : ScalarPath os base j s v events u) (h : ScalarEnd os base u t w) :
    ScalarEnd os base s t w := by
  have out := p.result
  have keep := h.update
  rw [out.stack] at keep
  exact {
    cursor := h.cursor
    stack := h.stack.trans out.stack
    valid := h.valid.trans out.valid
    winner := h.winner.trans out.winner
    output := h.output.trans out.output
    counter := h.counter.trans out.counter
    pool := h.pool.trans out.pool
    platform := h.platform.trans out.platform
    update := scalar_update j out.update keep }

theorem ScalarCursor.sequence (order : ScalarOrder n rest)
    (h : ScalarCursor os base n s v) (g : ScalarCursor os base n t w)
    (stack : s.sp = t.sp) (pool : s.readReg64 .x26 = t.readReg64 .x26) :
    ∃ u z events, ScalarRun os base rest s v events u ∧ ScalarRun os base rest t w events z ∧
      ScalarEnd os base s u (rest.foldl scalarStep v) ∧ ScalarEnd os base t z (rest.foldl scalarStep w) := by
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
    (h : ScalarEnd os base s t ((List.finRange 9).foldl scalarStep (initialCells r d e k old))) :
    (readLimbs t.mem (t.sp + 808#64)).value = scalarCalls r d e k :=
  (h.cursor.state.read .s).trans (scalar_result r d e k old)

end Crypto.Secp256k1.Sign.ARM64
