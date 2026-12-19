import Proofs.Secp256k1Sign.RISCVResidueStart
import Proofs.Secp256k1Sign.RISCVUpdate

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
attribute [local irreducible] reducedState residueTrace scalarStep initialCells generatorX scalarCalls scalarInputs

structure Calculate (base : BitVec 64) (s : CPU) (d e : Fn) (nonce : Nat) : Prop where
  start : ResidueStart base s nonce
  frame : SigningFrame s.mem (s.reg 2) d.val e.val
  key : valuesAt s.mem (s.reg 2) .k = (operand nonce).val
  point : (xWords s).value = generatorX (operand nonce)

inductive Calculation (base : BitVec 64) (s : CPU) (d e : Fn) (nonce : Nat) :
    List (List Crypto.RISCV64.Access) → CPU → Prop where
  | path {t events} (h : Calculate base s d e nonce)
      (reduce : Crypto.RISCV64.Linked.Replay (program base) s (residueTrace s) (reducedState s))
      (body : ScalarRun base (List.finRange 9) (reducedState s) (scalarInputs s d e nonce) events t)
      (out : ScalarEnd base (reducedState s) t ((List.finRange 9).foldl scalarStep (scalarInputs s d e nonce))) :
    Calculation base s d e nonce (residueTrace s ++ events) t

variable {base nonce d e events} {s t : CPU}

theorem Calculate.paired {d₂ e₂ nonce₂} (h : Calculate base s d e nonce) (k : Calculate base t d₂ e₂ nonce₂)
    (stack : s.reg 2 = t.reg 2) (pool : s.reg 25 = t.reg 25) :
    ∃ u z events, Calculation base s d e nonce events u ∧ Calculation base t d₂ e₂ nonce₂ events z := by
  have left := h.start.cursor h.frame h.key
  have right := k.start.cursor k.frame k.key
  obtain ⟨u,z,events,p,q,l,r⟩ := ScalarCursor.sequence scalar_order left right
    (h.start.effect.stack.trans (stack.trans k.start.effect.stack.symm))
    (h.start.effect.pool.trans (pool.trans k.start.effect.pool.symm))
  refine ⟨u,z,_,.path h h.start.replay p l,?_⟩
  rw [h.start.paired k.start stack pool]
  exact .path k k.start.replay q r

structure Calculated (base : BitVec 64) (s t : CPU) (d e : Fn) (nonce : Nat) : Prop where
  context : ScalarContext base (t.reg 2) (t.reg 25) t
  pc : t.pc = base + BitVec.ofNat 64 (scalarPC 9)
  stack : t.reg 2 = s.reg 2
  winner : t.reg 20 = s.reg 20
  counter : t.reg 21 = s.reg 21
  pool : t.reg 25 = s.reg 25
  output : t.reg 19 = s.reg 19
  flags : ∀ old, s.reg 20 = bit64 old →
    SelectionInput t old (valid nonce) (nonzero (reduceOrder (xWords s)))
  point : (xWords s).value = generatorX (operand nonce)
  signature : (sWords t).value = scalarCalls ((xWords s).value % order) d.val e.val (operand nonce).val
  input : (readLimbs t.mem (t.reg 2 + 712#64)).value = (xWords s).value
  frame : SigningFrame t.mem (t.reg 2) d.val e.val
  retain : BufferUpdate s.mem t.mem (s.reg 2) 992 776 160

theorem Calculation.result (p : Calculation base s d e nonce events t) :
    Calculated base s t d e nonce := by
  cases p with
  | path h reduce body out =>
    have red := h.start.effect
    have fst := h.start.update
    have snd := out.update
    rw [red.stack] at snd
    have update : BufferUpdate s.mem t.mem (s.reg 2) 992 776 160 := by
      refine ⟨fst.space,by decide,?_⟩
      intro p bot top
      exact (snd.keep p bot (by omega)).trans (fst.keep p bot (by omega))
    have stack := out.stack.trans red.stack
    have winner := out.winner.trans red.winner
    refine {
      context := out.cursor.context
      pc := out.cursor.pc
      stack := stack
      winner := winner
      counter := out.counter.trans red.counter
      pool := out.pool.trans red.pool
      output := out.output.trans red.output
      flags := fun old full => ⟨winner.trans full,out.valid.trans red.nonce,out.prior.trans red.flag⟩
      point := h.point
      signature := ?_
      input := ?_
      frame := by rw [stack]; exact update.signing (by decide) h.frame
      retain := update }
    · unfold scalarInputs at out
      exact out.value
    · rw [stack,update.word 712 (by decide) (by decide)]
      rfl

end Crypto.Secp256k1.Sign.RISCV64
