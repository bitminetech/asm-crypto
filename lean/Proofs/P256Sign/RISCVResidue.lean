import Proofs.P256Sign.RISCVStageReplay
import Proofs.P256Sign.RISCVPick
import Proofs.P256Sign.RISCVExitTrace

namespace Crypto.P256.Sign.RISCV64
open Crypto.P256.PublicKey (order orderWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Crypto.X25519.Invert.RISCV64 (observations observations_append)

set_option maxRecDepth 22000
set_option maxHeartbeats 3200000
attribute [local irreducible] runOps

def residueHead := (fetchWords 712 4 ++ reduction) ++ qualify true
def residueCode := residueHead ++ storeWords 776 4 4

theorem residue_bytes : span 597 42 = residueHead := by decide +kernel

def xWords (s : CPU) := wordsAt s (s.reg 2 + 712#64)

structure ResidueInput (s : CPU) (b : Bool) : Prop where
  table : wordsAt s (s.reg 25) = orderWords
  flag : s.reg 22 = bit64 b

structure ResidueHead (s t : CPU) (b : Bool) : Prop where
  words : scalarWords t = reduceOrder (xWords s)
  pc : t.pc = s.pc + 166#64
  memory : t.mem = s.mem
  flag : t.reg 23 = bit64 (nonzero (reduceOrder (xWords s)))
  nonce : t.reg 22 = bit64 b
  stack : t.reg 2 = s.reg 2
  output : t.reg 19 = s.reg 19
  winner : t.reg 20 = s.reg 20
  counter : t.reg 21 = s.reg 21
  pool : t.reg 25 = s.reg 25

theorem fetched_table {s t : CPU} {off width} (f : Fetched s t off width)
    (table : wordsAt s (s.reg 25) = orderWords) : wordsAt t (t.reg 25) = orderWords := by
  unfold wordsAt at *
  rw [f.memory,f.table]
  exact table

theorem residue_head {s b} (h : ResidueInput s b) : ResidueHead s (runOps residueHead s) b := by
  let u := runOps (fetchWords 712 4) s
  let v := runOps reduction u
  have a : Fetched s u 712 4 := fetch_effect s 712 4
  have d : scalarWords v = reduceOrder (scalarWords u) ∧ Kept 134 u v :=
    reduction_effect u (fetched_table a h.table)
  have c := d.2
  have q := qualify_effect true v
  rw [residueHead,run_append,run_append]
  change ResidueHead s (runOps (qualify true) v) b
  have value : scalarWords v = reduceOrder (xWords s) := by rw [d.1,a.words];rfl
  refine ⟨q.words.trans value,?_,q.memory.trans (c.memory.trans a.memory),?_,q.nonce.trans (c.r22.trans (a.valid.trans h.flag)),?_,?_,?_,?_,?_⟩
  · rw [q.pc,c.pc,a.pc];simp [BitVec.add_assoc]
  · rw [← value];exact q.flag
  · exact q.stack.trans (c.stack.trans a.stack)
  · exact q.output.trans (c.r19.trans a.output)
  · exact q.full.trans (c.r20.trans a.selected)
  · exact q.counter.trans (c.r21.trans a.counter)
  · exact q.pool.trans (c.r25.trans a.table)

structure ResidueResult (s t : CPU) (b : Bool) : Prop where
  slot : Stored s.mem t.mem (s.reg 2 + 776#64) ((xWords s).value % order)
  pc : t.pc = s.pc + 182#64
  flag : t.reg 23 = bit64 (nonzero (reduceOrder (xWords s)))
  nonce : t.reg 22 = bit64 b
  stack : t.reg 2 = s.reg 2
  output : t.reg 19 = s.reg 19
  winner : t.reg 20 = s.reg 20
  counter : t.reg 21 = s.reg 21
  pool : t.reg 25 = s.reg 25

theorem residue_effect {s b} (h : ResidueInput s b) :
    ResidueResult s (runOps residueCode s) b := by
  let u := runOps residueHead s
  have a : ResidueHead s u b := residue_head h
  have d := store_effect 776 4 4 u
  rw [residueCode,run_append]
  change ResidueResult s (runOps (storeWords 776 4 4) u) b
  have mem := d.memory
  rw [a.memory,a.stack,a.words] at mem
  constructor
  · rw [show Sign.order = PublicKey.order from rfl, ← reduceOrder_value];exact store_limbs mem
  · rw [d.pc,a.pc,BitVec.add_assoc];rfl
  all_goals simp only [CPU.reg,d.saved]
  · exact a.flag
  · exact a.nonce
  · exact a.stack
  · exact a.output
  · exact a.winner
  · exact a.counter
  · exact a.pool

end Crypto.P256.Sign.RISCV64
