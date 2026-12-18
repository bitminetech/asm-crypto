import Proofs.BlsAggregate.RISCVRound
import Proofs.BlsAggregate.RISCVLaunch
import Proofs.BlsAggregate.ChildStack
import Proofs.BlsG2Uncompress.RISCVSerialPair

set_option maxRecDepth 22000
set_option maxHeartbeats 2800000
namespace Crypto.BlsAggregate.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsG2Uncompress.RISCV64 (SerialDone callerBytes callerInput callerStack callerOutput
  SerialStart PairedInput PairedRuns serial_paired)
open EthLib.Cryptography.Bls (G2 BLSSignature)

structure Parsing (o : CPU) (i : Nat) (k : BLSSignature) (p : G2) (t : CPU) : Prop where
  entry : t.pc = Child.parse.receiver o.pc
  link : t.reg 1#5 = o.pc + 194#64
  regs : Registers o i (side i) t
  source : t.reg 10#5 = ((header o).slot i).base
  dest : t.reg 11#5 = (layoutAt o).low + 288#64
  bytes : callerBytes t = k
  acc : Accumulator (layoutAt o) (savedMemory o) i p t.mem

variable {o s t u : CPU} {i : Nat} {p : G2} {k : BLSSignature} {tail : Signatures}

theorem RoundReady.parse (r : RoundReady o i (k::tail) p s) (v : Placed o) :
    Parsing o i k p (parseEntry s) := by
  obtain ⟨pc,link,sp,src,dst,a,b,c,d,e,m⟩ := parse_entry o.pc s r.position.pc
  have regs := r.position.regs
  refine ⟨pc,link,⟨sp.trans regs.stack,a.trans regs.destination,b.trans regs.cursor,
    c.trans regs.count,d.trans regs.left,e.trans regs.right⟩,src.trans regs.cursor,?_,?_,?_⟩
  · rw [dst,regs.stack]
  · rw [callerBytes,m,src,regs.cursor]
    exact r.current v
  · rw [m]; exact r.acc

private theorem aligned_link (p : Addr) (aligned : p.toNat % 2 = 0) : p &&& ~~~(1#64) = p := by
  have clear : p &&& 1#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change p.toNat &&& (2 ^ 1 - 1) = 0
    exact (Nat.and_two_pow_sub_one_eq_mod _ _).trans aligned
  calc
    p &&& ~~~(1#64) = (p &&& ~~~(1#64)) ||| (p &&& 1#64) := by rw [clear, BitVec.or_zero]
    _ = p &&& (~~~(1#64) ||| 1#64) := by rw [BitVec.and_or_distrib_left]
    _ = p := by rw [BitVec.not_or_self, BitVec.and_allOnes]


theorem Parsing.finish (v : Placed o) (aligned : o.pc.toNat % 2 = 0)
    (r : Parsing o i k p t) (z : SerialDone t u)
    (frame : ∀ x, ¬(callerStack t).Contains x → ¬(callerOutput t).Contains x →
      u.mem.cells x = t.mem.cells x) : Decompressed o i k p u := by
  have f : ∀ x, ¬(layoutAt o).callee.Contains x → ¬(layoutAt o).point.Contains x →
      u.mem.cells x = t.mem.cells x := by
    intro x away tmp
    apply frame
    · rw [callerStack,r.regs.stack]
      exact fun h => away (v.good.localStack 1936 (by change 1936 ≤ 2624; decide) x h)
    · rw [callerOutput,r.dest]
      rw [Stack.point_eq] at tmp
      exact tmp
  refine ⟨⟨?_,⟨z.stack.trans r.regs.stack,(z.saved 3).trans r.regs.destination,
    (z.saved 4).trans r.regs.cursor,(z.saved 5).trans r.regs.count,(z.saved 6).trans r.regs.left,
    (z.saved 7).trans r.regs.right⟩⟩,r.acc.parsed v.good f ?_ ?_⟩
  · rw [z.address,r.link]
    apply aligned_link
    rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64),Nat.add_mod,aligned]
    rfl
  · change u.reg 10#5 = _
    rw [z.status,r.bytes]
  · intro q success
    have h := z.coordinates q (by rw [r.bytes];exact success)
    rw [r.dest] at h
    exact h

theorem parse_children {other : CPU} (same : o.pc = other.pc)
    (stack : o.reg 2#5 = other.reg 2#5) (layout : header o = header other)
    (l : Parsing o i k p s) (r : Parsing other i k p t)
    (a : SerialStart (Child.parse.receiver o.pc) s)
    (b' : SerialStart (Child.parse.receiver o.pc) t) :
    PairedRuns (Child.parse.receiver o.pc) s t := by
  have eq : layoutAt o = layoutAt other := by rw [layoutAt,layoutAt,stack]
  apply serial_paired a b'
  refine ⟨⟨by rw [l.entry,r.entry,same],?_⟩,l.bytes.trans r.bytes.symm⟩
  intro reg member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact (Crypto.RISCV64.reg_zero s).trans (Crypto.RISCV64.reg_zero t).symm
  · rw [l.regs.stack,r.regs.stack,eq]
  · rw [l.source,r.source,layout]
  · rw [l.dest,r.dest,eq]

#print axioms RoundReady.parse
#print axioms Parsing.finish
#print axioms parse_children

end Crypto.BlsAggregate.RISCV64
