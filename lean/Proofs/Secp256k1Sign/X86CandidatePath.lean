import Proofs.Secp256k1Sign.X86StagePath

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Baseline (Authority)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open ECDH.X86_64 (parentTrace)
open Crypto.P256.ModAdd (Words)
open PublicKey (orderWords orderWords_value valid)
open EthLib.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
attribute [local irreducible] stageState stageTrace generatorX scalarCalls eligible operand nonceValue

structure Begun (os : SignImage.X86_64.System) (base : BitVec 64) (a : Authority) (s t : Cpu) (d e : Fn) (z : Slots) : Prop where
  calculate : Calculate os base a t d e (nonceValue s)
  stack : t.regs.get .rsp = s.regs.get .rsp
  direction : t.flags.df = s.flags.df
  pool : t.regs.get .r15 = s.regs.get .r15
  output : t.regs.get .r14 = s.regs.get .r14
  counter : t.regs.get .r13 = s.regs.get .r13
  winner : t.regs.get .r12 = bit64 z.full
  slots : SlotsAt (byteView t.mem) (t.regs.get .rsp) z
  stable : Stable (byteView s.mem) (byteView t.mem) (s.regs.get .rsp) 920
  mac : ∀ {k v : ByteArray}, MacState (byteView s.mem) (s.regs.get .rsp) k v ByteArray.empty →
    MacState (byteView t.mem) (t.regs.get .rsp) k v ByteArray.empty

variable {os base a other d e z} {s t u : Cpu}

theorem DrawStart.begin_calc (h : DrawStart os base a s d e z)
    (g : Generated os base a (stageState s) t (operand (nonceValue s))) :
    Begun os base a s t d e z := by
  have out := h.effect
  have stack := g.stack.trans out.stack
  have pool := g.pool.trans out.pool
  have same : Stable (byteView s.mem) (byteView (stageState s).mem) (s.regs.get .rsp) 920 := h.update.outside
  have same' := g.stable
  rw [out.stack] at same'
  have stable := same.trans same'
  have ctx : ScalarContext os base a (t.regs.get .rsp) (t.regs.get .r15) t := by
    rw [stack,pool]
    exact h.context.transfer stable
  have start : ResidueStart os base a t (nonceValue s) :=
    ⟨ctx,g.pc,g.live,g.valid.trans out.flag⟩
  have key : valuesAt (byteView t.mem) (t.regs.get .rsp) .k = (operand (nonceValue s)).val := by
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
    direction := g.direction.trans (congrArg (fun z => z.2.2.2.2.2) h.replay.keeps_platform)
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

theorem Begun.choose {events} (h : DrawStart os base a s d e z) (begun : Begun os base a s t d e z)
    (p : Calculation os base a t d e (nonceValue s) events u) :
    Choose os base a u d e (nonceValue s) z (xWords t) := by
  have out := p.result
  refine ⟨out.context,out.pc,out.flags _ begun.winner,?_,out.point,out.signature,out.input,h.target⟩
  rw [out.stack]
  exact out.retain.slots (by decide) begun.slots

inductive CandidatePath (os : SignImage.X86_64.System) (base : BitVec 64) (a : Authority) (s : Cpu) (d e : Fn) (z : Slots) :
    List Crypto.X86_64.Event → Cpu → Prop where
  | run {t events} (start : DrawStart os base a s d e z)
      (stage : Crypto.X86_64.Linked.LinkedReplay (family os base) a s (stageTrace s) (stageState s))
      (points : GeneratorPath os base a (stageState s) (operand (nonceValue s)) events t) :
    CandidatePath os base a s d e z (stageTrace s ++ events) t

theorem CandidatePath.result {events} (p : CandidatePath os base a s d e z events t) :
    Begun os base a s t d e z := by
  cases p with
  | run start _ points => exact start.begin_calc points.result

theorem DrawStart.candidates {d₂ e₂ z₂} (h : DrawStart os base a s d e z) (g : DrawStart os base other t d₂ e₂ z₂)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (pool : s.regs.get .r15 = t.regs.get .r15) :
    ∃ l k events, CandidatePath os base a s d e z events l ∧ CandidatePath os base other t d₂ e₂ z₂ events k := by
  obtain ⟨l,k,events,p,q⟩ := h.multiply.paired g.multiply
    (h.effect.stack.trans (stack.trans g.effect.stack.symm))
  refine ⟨l,k,_,.run h h.replay p,?_⟩
  rw [h.same_stage g stack pool]
  exact .run g g.replay q

end Crypto.Secp256k1.Sign.X86_64
