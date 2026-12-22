import Proofs.Secp256k1Sign.ARMResidueStart
import Proofs.Secp256k1Sign.ARMUpdate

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
attribute [local irreducible] reducedState residueTrace scalarStep initialCells generatorX scalarCalls scalarInputs

structure Calculate (os : SignImage.ARM64.System) (base : BitVec 64) (s : State) (d e : Fn) (nonce : Nat) : Prop where
  start : ResidueStart os base s nonce
  frame : SigningFrame s.mem (s.sp) d.val e.val
  key : valuesAt s.mem (s.sp) .k = (operand nonce).val
  point : (xWords s).value = generatorX (operand nonce)

inductive Calculation (os : SignImage.ARM64.System) (base : BitVec 64) (s : State) (d e : Fn) (nonce : Nat) :
    List Crypto.ARM64.Imported.InstructionObservation → State → Prop where
  | path {t events} (h : Calculate os base s d e nonce)
      (reduce : Crypto.ARM64.Linked.LinkedExecution (program os base) s (residueTrace s) (reducedState s))
      (body : ScalarRun os base (List.finRange 9) (reducedState s) (scalarInputs s d e nonce) events t)
      (out : ScalarEnd os base (reducedState s) t ((List.finRange 9).foldl scalarStep (scalarInputs s d e nonce))) :
    Calculation os base s d e nonce (residueTrace s ++ events) t

variable {os base nonce d e events} {s t : State}

theorem ResidueStart.pool (h : ResidueStart os base s nonce) :
    (reducedState s).readReg64 .x26 = s.readReg64 .x26 :=
  h.effect.saved 26 (by decide) (by decide) (by decide) (by decide)

theorem Calculate.paired {d₂ e₂ nonce₂} (h : Calculate os base s d e nonce) (k : Calculate os base t d₂ e₂ nonce₂)
    (stack : s.sp = t.sp) (pool : s.readReg64 .x26 = t.readReg64 .x26) :
    ∃ u z events, Calculation os base s d e nonce events u ∧ Calculation os base t d₂ e₂ nonce₂ events z := by
  have left := h.start.cursor h.frame h.key
  have right := k.start.cursor k.frame k.key
  obtain ⟨u,z,events,p,q,l,r⟩ := ScalarCursor.sequence scalar_order left right
    (h.start.effect.stack.trans (stack.trans k.start.effect.stack.symm))
    (h.start.pool.trans (pool.trans k.start.pool.symm))
  refine ⟨u,z,_,.path h h.start.replay p l,?_⟩
  rw [h.start.paired k.start stack pool]
  exact .path k k.start.replay q r

structure Calculated (os : SignImage.ARM64.System) (base : BitVec 64) (s t : State) (d e : Fn) (nonce : Nat) : Prop where
  context : ScalarContext os base (t.sp) (t.readReg64 .x26) t
  pc : t.pc = base + BitVec.ofNat 64 (scalarPC 9)
  stack : t.sp = s.sp
  winner : t.readReg64 .x23 = s.readReg64 .x23
  counter : t.readReg64 .x24 = s.readReg64 .x24
  pool : t.readReg64 .x26 = s.readReg64 .x26
  output : t.readReg64 .x21 = s.readReg64 .x21
  platform : t.readReg64 .x18 = s.readReg64 .x18
  flags : ∀ old, s.readReg64 .x23 = bit64 old →
    SelectionInput t old (valid nonce) (nonzero (reduceOrder (xWords s)))
  point : (xWords s).value = generatorX (operand nonce)
  signature : (sWords t).value = scalarCalls ((xWords s).value % order) d.val e.val (operand nonce).val
  input : (readLimbs t.mem (t.sp + 712#64)).value = (xWords s).value
  frame : SigningFrame t.mem (t.sp) d.val e.val
  retain : BufferUpdate s.mem t.mem (s.sp) 928 776 160

theorem Calculation.result (p : Calculation os base s d e nonce events t) :
    Calculated os base s t d e nonce := by
  cases p with
  | path h reduce body out =>
    have red := h.start.effect
    have fst := h.start.update
    have snd := out.update
    rw [red.stack] at snd
    have update : BufferUpdate s.mem t.mem (s.sp) 928 776 160 := by
      refine ⟨fst.space,by decide,?_⟩
      intro p bot top
      exact (snd.keep p bot (by omega)).trans (fst.keep p bot (by omega))
    have stack := out.stack.trans red.stack
    have winner := out.winner.trans (red.saved 23 (by decide) (by decide) (by decide) (by decide))
    refine {
      context := out.cursor.context
      pc := out.cursor.pc
      stack := stack
      winner := winner
      counter := out.counter.trans (red.saved 24 (by decide) (by decide) (by decide) (by decide))
      pool := out.pool.trans (red.saved 26 (by decide) (by decide) (by decide) (by decide))
      output := out.output.trans (red.saved 21 (by decide) (by decide) (by decide) (by decide))
      platform := out.platform.trans (red.saved 18 (by decide) (by decide) (by decide) (by decide))
      flags := fun old full => ⟨winner.trans full,out.valid.trans red.flag,out.cursor.live⟩
      point := h.point
      signature := ?_
      input := ?_
      frame := by rw [stack]; exact update.signing (by decide) h.frame
      retain := update }
    · unfold scalarInputs at out
      exact out.value
    · rw [stack,update.word 712 (by decide) (by decide)]
      rfl

end Crypto.Secp256k1.Sign.ARM64
