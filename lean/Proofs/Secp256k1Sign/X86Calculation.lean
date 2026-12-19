import Proofs.Secp256k1Sign.X86ResidueStart
import Proofs.Secp256k1Sign.X86Update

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
attribute [local irreducible] reducedState residueTrace scalarStep initialCells generatorX scalarCalls scalarInputs

structure Calculate (os : SignImage.X86_64.System) (base : BitVec 64) (a : Authority) (s : Cpu) (d e : Fn) (nonce : Nat) : Prop where
  start : ResidueStart os base a s nonce
  frame : SigningFrame (byteView s.mem) (s.regs.get .rsp) d.val e.val
  key : valuesAt (byteView s.mem) (s.regs.get .rsp) .k = (operand nonce).val
  point : (xWords s).value = generatorX (operand nonce)

inductive Calculation (os : SignImage.X86_64.System) (base : BitVec 64) (a : Authority) (s : Cpu) (d e : Fn) (nonce : Nat) :
    List Crypto.X86_64.Event → Cpu → Prop where
  | path {t events} (h : Calculate os base a s d e nonce)
      (reduce : Crypto.X86_64.Linked.LinkedReplay (family os base) a s (residueTrace s) (reducedState s))
      (body : ScalarRun os base a (List.finRange 9) (reducedState s) (scalarInputs s d e nonce) events t)
      (out : ScalarEnd os base a (reducedState s) t ((List.finRange 9).foldl scalarStep (scalarInputs s d e nonce))) :
    Calculation os base a s d e nonce (residueTrace s ++ events) t

variable {os base a other nonce d e events} {s t : Cpu}

theorem Calculate.paired {d₂ e₂ nonce₂} (h : Calculate os base a s d e nonce) (k : Calculate os base other t d₂ e₂ nonce₂)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (pool : s.regs.get .r15 = t.regs.get .r15) :
    ∃ u z events, Calculation os base a s d e nonce events u ∧ Calculation os base other t d₂ e₂ nonce₂ events z := by
  have left := h.start.cursor h.frame h.key
  have right := k.start.cursor k.frame k.key
  obtain ⟨u,z,events,p,q,l,r⟩ := ScalarCursor.sequence scalar_order left right
    (h.start.effect.stack.trans (stack.trans k.start.effect.stack.symm))
    (h.start.effect.pool.trans (pool.trans k.start.effect.pool.symm))
  refine ⟨u,z,_,.path h h.start.replay p l,?_⟩
  rw [h.start.paired k.start stack pool]
  exact .path k k.start.replay q r

structure Calculated (os : SignImage.X86_64.System) (base : BitVec 64) (a : Authority) (s t : Cpu) (d e : Fn) (nonce : Nat) : Prop where
  context : ScalarContext os base a (t.regs.get .rsp) (t.regs.get .r15) t
  pc : t.rip = base + BitVec.ofNat 64 (scalarPC 9)
  stack : t.regs.get .rsp = s.regs.get .rsp
  direction : t.flags.df = s.flags.df
  winner : t.regs.get .r12 = s.regs.get .r12
  counter : t.regs.get .r13 = s.regs.get .r13
  pool : t.regs.get .r15 = s.regs.get .r15
  output : t.regs.get .r14 = s.regs.get .r14
  flags : ∀ old, s.regs.get .r12 = bit64 old →
    SelectionInput t old (valid nonce) (nonzero (reduceOrder (xWords s)))
  point : (xWords s).value = generatorX (operand nonce)
  signature : (sWords t).value = scalarCalls ((xWords s).value % order) d.val e.val (operand nonce).val
  input : (readLimbs (byteView t.mem) (t.regs.get .rsp + 712#64)).value = (xWords s).value
  frame : SigningFrame (byteView t.mem) (t.regs.get .rsp) d.val e.val
  retain : BufferUpdate (byteView s.mem) (byteView t.mem) (s.regs.get .rsp) 920 776 160

theorem Calculation.result (p : Calculation os base a s d e nonce events t) :
    Calculated os base a s t d e nonce := by
  cases p with
  | path h reduce body out =>
    have red := h.start.effect
    have fst := h.start.update
    have snd := out.update
    rw [red.stack] at snd
    have update : BufferUpdate (byteView s.mem) (byteView t.mem) (s.regs.get .rsp) 920 776 160 := by
      refine ⟨fst.space,by decide,?_⟩
      intro p bot top
      exact (snd.keep p bot (by omega)).trans (fst.keep p bot (by omega))
    have stack := out.stack.trans red.stack
    have winner := out.winner.trans red.winner
    refine {
      context := out.cursor.context
      pc := out.cursor.pc
      stack := stack
      direction := out.direction.trans (congrArg (fun z => z.2.2.2.2.2) reduce.keeps_platform)
      winner := winner
      counter := out.counter.trans red.counter
      pool := out.pool.trans red.pool
      output := out.output.trans red.output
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

end Crypto.Secp256k1.Sign.X86_64
