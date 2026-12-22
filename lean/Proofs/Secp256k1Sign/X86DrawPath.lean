import Proofs.Secp256k1Sign.X86CandidatePath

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
attribute [local irreducible] generatorX scalarCalls eligible operand nonceValue draw Slots.merge

inductive DrawPath (os : SignImage.X86_64.System) (base : BitVec 64) (a : Authority) (s : Cpu) (d e : Fn) (z : Slots) :
    List Crypto.X86_64.Event → Cpu → Prop where
  | run {l u t first middle last} (point : CandidatePath os base a s d e z first l)
      (arithmetic : Calculation os base a l d e (nonceValue s) middle u)
      (selection : ChoicePath os base a u (z.merge (draw d e (nonceValue s))) last t) :
    DrawPath os base a s d e z (first ++ middle ++ last) t

structure DrawResult (os : SignImage.X86_64.System) (base : BitVec 64) (a : Authority) (s t : Cpu) (d e : Fn) (value : Slots) : Prop where
  context : ScalarContext os base a (t.regs.get .rsp) (t.regs.get .r15) t
  pc : t.rip = base + 0x7aa#64
  stack : t.regs.get .rsp = s.regs.get .rsp
  live : t.ms = none
  direction : t.flags.df = s.flags.df
  pool : t.regs.get .r15 = s.regs.get .r15
  output : t.regs.get .r14 = s.regs.get .r14
  counter : t.regs.get .r13 = s.regs.get .r13
  winner : t.regs.get .r12 = bit64 value.full
  slots : SlotsAt (byteView t.mem) (t.regs.get .rsp) value
  frame : SigningFrame (byteView t.mem) (t.regs.get .rsp) d.val e.val
  stable : Stable (byteView s.mem) (byteView t.mem) (s.regs.get .rsp) 920
  mac : ∀ {k v : ByteArray}, MacState (byteView s.mem) (s.regs.get .rsp) k v ByteArray.empty →
    MacState (byteView t.mem) (t.regs.get .rsp) k v ByteArray.empty

variable {os base a other d e z events} {s t : Cpu}

theorem DrawStart.paired {d₂ e₂ z₂} (h : DrawStart os base a s d e z) (g : DrawStart os base other t d₂ e₂ z₂)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (pool : s.regs.get .r15 = t.regs.get .r15) :
    ∃ l k events, DrawPath os base a s d e z events l ∧ DrawPath os base other t d₂ e₂ z₂ events k := by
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

theorem DrawPath.result (p : DrawPath os base a s d e z events t) :
    DrawResult os base a s t d e (z.merge (draw d e (nonceValue s))) := by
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
      direction := (congrArg (fun z => z.2.2.2.2.2) selection.run.keeps_platform).trans (m.direction.trans l.direction)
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

end Crypto.Secp256k1.Sign.X86_64
