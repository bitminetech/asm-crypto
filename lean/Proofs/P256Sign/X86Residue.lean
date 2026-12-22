import Proofs.P256Sign.X86StageReplay
import Proofs.P256Sign.X86Pick
import Proofs.P256Sign.X86ExitTrace

namespace Crypto.P256.Sign.X86_64
open Crypto.P256.PublicKey (order orderWords)
open X86
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open Crypto.X86_64 (byteView)
open Crypto.P256.PointLoad.X86_64 (limbs)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.Poly1305.X86_64 (execute_append)
open ECDH.X86_64 (parentTrace trace_append)

set_option maxRecDepth 22000
set_option maxHeartbeats 3200000
attribute [local irreducible] runOps

def residueHead := (fetchWords 712 ++ reduction) ++ qualify
def residueCode := residueHead ++ storeWords 776

theorem residue_bytes (os) : span os 267 22 = residueHead := by cases os <;> decide +kernel

def xWords (s : Cpu) := readLimbs s.mem (s.regs.get .rsp + 712#64)

structure ResidueInput (s : Cpu) (b : Bool) : Prop where
  live : s.ms = none
  table : modulusWordsAt s = orderWords
  flag : s.regs.get .rbp = bit64 b

structure ResidueHead (s t : Cpu) (b : Bool) : Prop where
  words : limbs t = reduceOrder (xWords s)
  pc : t.rip = s.rip + 93#64
  memory : t.mem = s.mem
  flag : t.regs.get .rbp = bit64 (b && nonzero (reduceOrder (xWords s)))
  live : t.ms = none
  stack : t.regs.get .rsp = s.regs.get .rsp
  output : t.regs.get .r14 = s.regs.get .r14
  winner : t.regs.get .r12 = s.regs.get .r12
  counter : t.regs.get .r13 = s.regs.get .r13
  pool : t.regs.get .r15 = s.regs.get .r15

theorem fetched_table {s t : Cpu} {off} (f : Fetched s t off)
    (table : modulusWordsAt s = orderWords) : modulusWordsAt t = orderWords := by
  unfold modulusWordsAt at *
  rw [f.memory,f.saved .r15 (by decide) (by decide) (by decide) (by decide)]
  exact table

theorem residue_head {s b} (h : ResidueInput s b) : ResidueHead s (runOps residueHead s) b := by
  let u := runOps (fetchWords 712) s
  let v := runOps reduction u
  have a : Fetched s u 712 := fetch_effect s 712 h.live
  have c : Reduced u v := reduction_effect u a.live (fetched_table a h.table)
  have rbp := (c.regs .rbp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
    ((a.saved .rbp (by decide) (by decide) (by decide) (by decide)).trans h.flag)
  have q := qualify_effect v c.live b rbp
  rw [residueHead,execute_append,execute_append]
  change ResidueHead s (runOps (qualify) v) b
  have value : limbs v = reduceOrder (xWords s) := by rw [c.words,a.words];rfl
  refine ⟨q.words.trans value,?_,q.memory.trans (c.memory.trans a.memory),?_,q.live,?_,?_,?_,?_,?_⟩
  · rw [q.pc,c.pc,a.pc];simp [BitVec.add_assoc]
  · rw [← value];exact q.flag
  · exact (q.saved .rsp (by decide) (by decide) (by decide)).trans
      ((c.regs .rsp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        (a.saved .rsp (by decide) (by decide) (by decide) (by decide)))
  · exact (q.saved .r14 (by decide) (by decide) (by decide)).trans
      ((c.regs .r14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        (a.saved .r14 (by decide) (by decide) (by decide) (by decide)))
  · exact (q.saved .r12 (by decide) (by decide) (by decide)).trans
      ((c.regs .r12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        (a.saved .r12 (by decide) (by decide) (by decide) (by decide)))
  · exact (q.saved .r13 (by decide) (by decide) (by decide)).trans
      ((c.regs .r13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        (a.saved .r13 (by decide) (by decide) (by decide) (by decide)))
  · exact (q.saved .r15 (by decide) (by decide) (by decide)).trans
      ((c.regs .r15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        (a.saved .r15 (by decide) (by decide) (by decide) (by decide)))

structure ResidueResult (s t : Cpu) (b : Bool) : Prop where
  slot : Stored (byteView s.mem) (byteView t.mem) (s.regs.get .rsp + 776#64) ((xWords s).value % order)
  pc : t.rip = s.rip + 125#64
  flag : t.regs.get .rbp = bit64 (b && nonzero (reduceOrder (xWords s)))
  live : t.ms = none
  stack : t.regs.get .rsp = s.regs.get .rsp
  output : t.regs.get .r14 = s.regs.get .r14
  winner : t.regs.get .r12 = s.regs.get .r12
  counter : t.regs.get .r13 = s.regs.get .r13
  pool : t.regs.get .r15 = s.regs.get .r15

theorem residue_effect {s b} (h : ResidueInput s b) :
    ResidueResult s (runOps residueCode s) b := by
  let u := runOps residueHead s
  have a : ResidueHead s u b := residue_head h
  have d := store_effect 776 u a.live
  rw [residueCode,execute_append]
  change ResidueResult s (runOps (storeWords 776) u) b
  have mem := d.memory
  rw [a.memory,a.stack,a.words] at mem
  constructor
  · rw [show Sign.order = PublicKey.order from rfl, ← reduceOrder_value];exact store_limbs mem
  · rw [d.pc,a.pc,BitVec.add_assoc];rfl
  case live => exact d.live
  all_goals simp only [d.saved]
  · exact a.flag
  · exact a.stack
  · exact a.output
  · exact a.winner
  · exact a.counter
  · exact a.pool

end Crypto.P256.Sign.X86_64
