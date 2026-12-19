import Proofs.Secp256k1Sign.RISCVCandidatePath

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
attribute [local irreducible] generatorX scalarCalls eligible operand nonceValue draw Slots.merge

inductive DrawPath (base : BitVec 64) (s : CPU) (d e : Fn) (z : Slots) :
    List (List Crypto.RISCV64.Access) → CPU → Prop where
  | run {l u t first middle last} (point : CandidatePath base s d e z first l)
      (arithmetic : Calculation base l d e (nonceValue s) middle u)
      (selection : ChoicePath base u (z.merge (draw d e (nonceValue s))) last t) :
    DrawPath base s d e z (first ++ middle ++ last) t

structure DrawResult (base : BitVec 64) (s t : CPU) (d e : Fn) (value : Slots) : Prop where
  context : ScalarContext base (t.reg 2) (t.reg 25) t
  pc : t.pc = base + 0x984#64
  stack : t.reg 2 = s.reg 2
  pool : t.reg 25 = s.reg 25
  output : t.reg 19 = s.reg 19
  counter : t.reg 21 = s.reg 21
  winner : t.reg 20 = bit64 value.full
  slots : SlotsAt t.mem (t.reg 2) value
  frame : SigningFrame t.mem (t.reg 2) d.val e.val
  stable : Stable s.mem t.mem (s.reg 2) 992
  mac : ∀ {k v : ByteArray}, MacState s.mem (s.reg 2) k v ByteArray.empty →
    MacState t.mem (t.reg 2) k v ByteArray.empty

variable {base d e z events} {s t : CPU}

theorem DrawStart.paired {d₂ e₂ z₂} (h : DrawStart base s d e z) (g : DrawStart base t d₂ e₂ z₂)
    (stack : s.reg 2 = t.reg 2) (pool : s.reg 25 = t.reg 25) :
    ∃ l k events, DrawPath base s d e z events l ∧ DrawPath base t d₂ e₂ z₂ events k := by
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
  exact ⟨y,w,_,.run p segment a₁,.run q segment' a₂⟩

theorem DrawPath.result (p : DrawPath base s d e z events t) :
    DrawResult base s t d e (z.merge (draw d e (nonceValue s))) := by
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
      pool := n.pool.trans (m.pool.trans l.pool)
      output := n.output.trans (m.output.trans l.output)
      counter := n.counter.trans (m.counter.trans l.counter)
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

end Crypto.Secp256k1.Sign.RISCV64
