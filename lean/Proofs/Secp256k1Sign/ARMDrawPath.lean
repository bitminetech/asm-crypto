import Proofs.Secp256k1Sign.ARMCandidatePath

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
attribute [local irreducible] generatorX scalarCalls eligible operand nonceValue draw Slots.merge

inductive DrawPath (os : SignImage.ARM64.System) (base : BitVec 64) (s : State) (d e : Fn) (z : Slots) :
    List Crypto.ARM64.Imported.InstructionObservation → State → Prop where
  | run {l u t first middle last} (point : CandidatePath os base s d e z first l)
      (arithmetic : Calculation os base l d e (nonceValue s) middle u)
      (selection : ChoicePath os base u (z.merge (draw d e (nonceValue s))) last t) :
    DrawPath os base s d e z (first ++ middle ++ last) t

structure DrawResult (os : SignImage.ARM64.System) (base : BitVec 64) (s t : State) (d e : Fn) (value : Slots) : Prop where
  context : ScalarContext os base (t.sp) (t.readReg64 .x26) t
  pc : t.pc = base + 0x4ec#64
  stack : t.sp = s.sp
  live : t.status = .Running
  pool : t.readReg64 .x26 = s.readReg64 .x26
  output : t.readReg64 .x21 = s.readReg64 .x21
  counter : t.readReg64 .x24 = s.readReg64 .x24
  platform : t.readReg64 .x18 = s.readReg64 .x18
  winner : t.readReg64 .x23 = bit64 value.full
  slots : SlotsAt t.mem (t.sp) value
  frame : SigningFrame t.mem (t.sp) d.val e.val
  stable : Stable s.mem t.mem (s.sp) 928
  mac : ∀ {k v : ByteArray}, MacState s.mem (s.sp) k v ByteArray.empty →
    MacState t.mem (t.sp) k v ByteArray.empty

variable {os base d e z events} {s t : State}

theorem DrawStart.paired {d₂ e₂ z₂} (h : DrawStart os base s d e z) (g : DrawStart os base t d₂ e₂ z₂)
    (stack : s.sp = t.sp) (pool : s.readReg64 .x26 = t.readReg64 .x26) :
    ∃ l k events, DrawPath os base s d e z events l ∧ DrawPath os base t d₂ e₂ z₂ events k := by
  obtain ⟨l,k,first,p,q⟩ := h.candidates g stack pool
  have left := p.result
  have right := q.result
  have st := left.stack.trans (stack.trans right.stack.symm)
  have pl := left.pool.trans (pool.trans right.pool.symm)
  obtain ⟨u,v,middle,segment,segment'⟩ := left.calculate.paired right.calculate st pl
  have one := left.choose h segment
  have two := right.choose g segment'
  obtain ⟨y,w,last,a₁,a₂⟩ := one.execute_pair two
    (segment.result.stack.trans (st.trans segment'.result.stack.symm))
    (segment.result.pool.trans (pl.trans segment'.result.pool.symm))
  exact ⟨y,w,_,.run p segment a₁,.run q segment' a₂⟩

theorem DrawPath.result (p : DrawPath os base s d e z events t) :
    DrawResult os base s t d e (z.merge (draw d e (nonceValue s))) := by
  cases p with
  | run point arithmetic selection =>
    have l := point.result
    have m := arithmetic.result
    have n := selection.result
    have write := selection.write
    have stack := m.stack.trans l.stack
    have a := m.retain
    have b := write.stable
    rw [l.stack] at a
    rw [stack] at b
    refine {
      context := selection.context
      pc := ?_
      stack := n.stack.trans stack
      live := n.live
      pool := n.pool.trans (m.pool.trans l.pool)
      output := n.output.trans (m.output.trans l.output)
      counter := n.counter.trans (m.counter.trans l.counter)
      platform := n.platform.trans (m.platform.trans l.platform)
      winner := n.full
      slots := n.slots
      frame := by rw [n.stack]; exact write.frame m.frame
      stable := (l.stable.trans a.outside).trans b
      mac := ?_ }
    · rw [n.pc,m.pc,BitVec.add_assoc]
      rfl
    · intro k v mac
      rw [n.stack]
      apply write.mac
      rw [m.stack]
      exact m.retain.mac (by decide) (l.mac mac)

end Crypto.Secp256k1.Sign.ARM64
