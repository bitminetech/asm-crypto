import Proofs.Secp256k1Sign.RISCVStagePath

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.P256.ModAdd (Words)
open PublicKey (orderWords orderWords_value valid)
open EthLib.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
attribute [local irreducible] stageState stageTrace generatorX scalarCalls eligible operand nonceValue

structure Begun (base : BitVec 64) (s t : CPU) (d e : Fn) (z : Slots) : Prop where
  calculate : Calculate base t d e (nonceValue s)
  stack : t.reg 2 = s.reg 2
  pool : t.reg 25 = s.reg 25
  output : t.reg 19 = s.reg 19
  counter : t.reg 21 = s.reg 21
  winner : t.reg 20 = bit64 z.full
  slots : SlotsAt t.mem (t.reg 2) z
  stable : Stable s.mem t.mem (s.reg 2) 992
  mac : ∀ {k v : ByteArray}, MacState s.mem (s.reg 2) k v ByteArray.empty →
    MacState t.mem (t.reg 2) k v ByteArray.empty

variable {base d e z} {s t u : CPU}

theorem DrawStart.begin_calc (h : DrawStart base s d e z)
    (g : Generated base (stageState s) t (operand (nonceValue s))) :
    Begun base s t d e z := by
  have out := h.effect
  have stack := g.stack.trans out.stack
  have pool := g.pool.trans out.pool
  have same : Stable s.mem (stageState s).mem (s.reg 2) 992 := h.update.outside
  have same' := g.stable
  rw [out.stack] at same'
  have stable := same.trans same'
  have ctx : ScalarContext base (t.reg 2) (t.reg 25) t := by
    rw [stack,pool]
    apply h.context.transfer stable
    rw [← stack]
    exact g.context.mul.window
  have start : ResidueStart base t (nonceValue s) :=
    ⟨ctx,g.pc,g.valid.trans out.flag⟩
  have key : valuesAt t.mem (t.reg 2) .k = (operand (nonceValue s)).val := by
    obtain ⟨mid,left,right⟩ := g.retain
    rw [g.stack]
    have a := left.word 488 (by decide) (by decide)
    have b := right.word 488 (by decide) (by decide)
    refine (congrArg Words.value (b.trans a)).trans ?_
    rw [out.stack]
    exact out.stored.value
  refine {
    calculate := ⟨start,g.frame (by rw [out.stack]; exact h.retained),key,g.value⟩
    stack := stack
    pool := pool
    output := g.output.trans out.output
    counter := g.counter.trans out.counter
    winner := g.winner.trans (out.winner.trans h.winner)
    slots := g.slots (by rw [out.stack]; exact h.update.slots (by decide) h.slots)
    stable := stable
    mac := ?_ }
  intro k v mac
  apply g.mac
  rw [out.stack]
  exact h.update.mac (by decide) mac

theorem Begun.choose {events} (h : DrawStart base s d e z) (begun : Begun base s t d e z)
    (p : Calculation base t d e (nonceValue s) events u) :
    Choose base u d e (nonceValue s) z (xWords t) := by
  have out := p.result
  refine ⟨out.context,out.pc,out.flags _ begun.winner,?_,out.point,out.signature,out.input,h.table⟩
  rw [out.stack]
  exact out.retain.slots (by decide) begun.slots

inductive CandidatePath (base : BitVec 64) (s : CPU) (d e : Fn) (z : Slots) :
    List (List Crypto.RISCV64.Access) → CPU → Prop where
  | run {t events} (start : DrawStart base s d e z)
      (stage : Crypto.RISCV64.Linked.Replay (program base) s (stageTrace s) (stageState s))
      (points : GeneratorPath base (stageState s) (operand (nonceValue s)) events t) :
    CandidatePath base s d e z (stageTrace s ++ events) t

theorem CandidatePath.result {events} (p : CandidatePath base s d e z events t) :
    Begun base s t d e z := by
  cases p with
  | run start _ points => exact start.begin_calc points.result

theorem DrawStart.candidates {d₂ e₂ z₂} (h : DrawStart base s d e z) (g : DrawStart base t d₂ e₂ z₂)
    (stack : s.reg 2 = t.reg 2) (pool : s.reg 25 = t.reg 25) :
    ∃ l k events, CandidatePath base s d e z events l ∧ CandidatePath base t d₂ e₂ z₂ events k := by
  obtain ⟨l,k,events,p,q⟩ := h.multiply.paired g.multiply
    (h.effect.stack.trans (stack.trans g.effect.stack.symm))
  refine ⟨l,k,_,.run h h.replay p,?_⟩
  rw [h.same_stage g stack pool]
  exact .run g g.replay q

end Crypto.Secp256k1.Sign.RISCV64
