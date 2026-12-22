import Proofs.Secp256k1Sign.ARMStagePath

namespace Crypto.Secp256k1.Sign.ARM64
open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open ECDH.ARM64 (Reads)
open Crypto.P256.ModAdd.ARM64 (WriteBlock)
open Crypto.P256.ModAdd (Words)
open PublicKey (orderWords orderWords_value valid)
open EthLib.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
attribute [local irreducible] stageState stageTrace generatorX scalarCalls eligible operand nonceValue

structure Begun (os : SignImage.ARM64.System) (base : BitVec 64) (s t : State) (d e : Fn) (z : Slots) : Prop where
  calculate : Calculate os base t d e (nonceValue s)
  stack : t.sp = s.sp
  pool : t.readReg64 .x26 = s.readReg64 .x26
  output : t.readReg64 .x21 = s.readReg64 .x21
  counter : t.readReg64 .x24 = s.readReg64 .x24
  platform : t.readReg64 .x18 = s.readReg64 .x18
  winner : t.readReg64 .x23 = bit64 z.full
  slots : SlotsAt t.mem (t.sp) z
  stable : Stable s.mem t.mem (s.sp) 928
  mac : ∀ {k v : ByteArray}, MacState s.mem (s.sp) k v ByteArray.empty →
    MacState t.mem (t.sp) k v ByteArray.empty

variable {os base d e z} {s t u : State}

theorem DrawStart.begin_calc (h : DrawStart os base s d e z)
    (g : Generated os base (stageState s) t (operand (nonceValue s))) :
    Begun os base s t d e z := by
  have out := h.effect
  have stack := g.stack.trans out.stack
  have pool := g.pool.trans out.pool
  have same : Stable s.mem (stageState s).mem (s.sp) 928 := h.update.outside
  have same' := g.stable
  rw [out.stack] at same'
  have stable := same.trans same'
  have ctx : ScalarContext os base (t.sp) (t.readReg64 .x26) t := by
    rw [stack,pool]
    apply h.context.transfer stable
    rw [← stack]
    exact g.context.mul.window
  have start : ResidueStart os base t (nonceValue s) :=
    ⟨ctx,g.pc,g.live,by rw [g.stack]; exact g.ptr,g.valid.trans out.flag⟩
  have key : valuesAt t.mem (t.sp) .k = (operand (nonceValue s)).val := by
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
    platform := g.platform.trans out.platform
    winner := g.winner.trans (out.winner.trans h.winner)
    slots := g.slots (by rw [out.stack]; exact h.update.slots (by decide) h.slots)
    stable := stable
    mac := ?_ }
  intro k v mac
  apply g.mac
  rw [out.stack]
  exact h.update.mac (by decide) mac

theorem Begun.choose {events} (_h : DrawStart os base s d e z) (begun : Begun os base s t d e z)
    (p : Calculation os base t d e (nonceValue s) events u) :
    Choose os base u d e (nonceValue s) z (xWords t) := by
  have out := p.result
  refine ⟨out.context,out.pc,out.flags _ begun.winner,?_,out.point,out.signature,out.input⟩
  rw [out.stack]
  exact out.retain.slots (by decide) begun.slots

inductive CandidatePath (os : SignImage.ARM64.System) (base : BitVec 64) (s : State) (d e : Fn) (z : Slots) :
    List Crypto.ARM64.Imported.InstructionObservation → State → Prop where
  | run {t events} (start : DrawStart os base s d e z)
      (stage : Crypto.ARM64.Linked.LinkedExecution (program os base) s (stageTrace s) (stageState s))
      (points : GeneratorPath os base (stageState s) (operand (nonceValue s)) events t) :
    CandidatePath os base s d e z (stageTrace s ++ events) t

theorem CandidatePath.result {events} (p : CandidatePath os base s d e z events t) :
    Begun os base s t d e z := by
  cases p with
  | run start _ points => exact start.begin_calc points.result

theorem DrawStart.candidates {d₂ e₂ z₂} (h : DrawStart os base s d e z) (g : DrawStart os base t d₂ e₂ z₂)
    (stack : s.sp = t.sp) (pool : s.readReg64 .x26 = t.readReg64 .x26) :
    ∃ l k events, CandidatePath os base s d e z events l ∧ CandidatePath os base t d₂ e₂ z₂ events k := by
  obtain ⟨l,k,events,p,q⟩ := h.multiply.paired g.multiply
    (h.effect.stack.trans (stack.trans g.effect.stack.symm))
  refine ⟨l,k,_,.run h h.replay p,?_⟩
  rw [h.same_stage g stack pool]
  exact .run g g.replay q

end Crypto.Secp256k1.Sign.ARM64
