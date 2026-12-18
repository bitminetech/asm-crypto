import Proofs.BlsAggregate.RISCVRotate
import Proofs.BlsAggregate.RISCVSaved
import Proofs.BlsAggregate.Accumulator

set_option maxRecDepth 20000
set_option maxHeartbeats 2700000
namespace Crypto.BlsAggregate.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open EthLib.Cryptography.Bls (G1 G2 BLSSignature BlsError)

def savedMemory (o : CPU) := (saved o).mem
def entries (o : CPU) := (header o).signatures o.mem

structure Position (o : CPU) (i : Nat) (off : Nat) (s : CPU) : Prop where
  pc : s.pc = o.pc + BitVec.ofNat 64 off
  regs : Registers o i (side i) s

structure RoundReady (o : CPU) (i : Nat) (ks : Signatures) (p : G2) (s : CPU) : Prop where
  position : Position o i 186 s
  suffix : (entries o).drop i = ks
  acc : Accumulator (layoutAt o) (savedMemory o) i p s.mem

structure Decompressed (o : CPU) (i : Nat) (k : BLSSignature) (p : G2) (s : CPU) : Prop where
  position : Position o i 194 s
  data : Parsed (layoutAt o) (savedMemory o) i p k s.mem (s.reg 10)

structure Adding (o : CPU) (i : Nat) (p q : G2) (s : CPU) : Prop where
  position : Position o i 196 s
  data : Operands (layoutAt o) (savedMemory o) i p q s.mem

structure Added (o : CPU) (i : Nat) (p : G2) (s : CPU) : Prop where
  position : Position o i 206 s
  acc : Accumulator (layoutAt o) (savedMemory o) (i+1) p s.mem

structure Compressing (o : CPU) (p : G2) (s : CPU) : Prop where
  position : Position o (header o).count 222 s
  acc : Accumulator (layoutAt o) (savedMemory o) (header o).count p s.mem

structure Rejected (o s : CPU) : Prop where
  pc : s.pc = o.pc + 238#64
  stack : s.reg 2#5 = (layoutAt o).low
  stable : Preserves (layoutAt o) (savedMemory o) s.mem

variable {o s t : CPU} {i : Nat} {p q : G2} {k : BLSSignature} {tail : Signatures}

theorem RoundReady.start (v : Placed o) (lit : literal o.mem (oneLiteral o.pc).base)
    (capt : Captured o s) (a : PreparedState o s t) :
    RoundReady o 0 (entries o) G1.zero t := by
  have value := a.memory
  rw [capt.memory] at value
  obtain ⟨stable,acc⟩ := started o v lit _ value
  exact ⟨⟨a.pc,a.regs⟩,rfl,stable,acc⟩

theorem RoundReady.current (v : Placed o) (r : RoundReady o i (k::tail) p s) :
    (header o).signatureAt s.mem i = k :=
  (saved_frame o v.good).read v r.acc.stable ⟨r.suffix⟩

def tested (s : CPU) := execute gate s

theorem Decompressed.checked (d : Decompressed o i k p s)
    : (tested s).pc = o.pc + (if s.reg 10 = 0#64 then 196#64 else 238#64) ∧
      Registers o i (side i) (tested s) ∧ (tested s).mem = s.mem := by
  have atPC := d.position.pc
  have r := d.position.regs
  have b := branch s
  rw [tested]
  refine ⟨?_,?_,b.mem⟩
  · rw [b.pc,atPC]
    split <;> rw [BitVec.add_assoc] <;> rfl
  · constructor <;> simp only [CPU.reg,b.regs]
    all_goals first | exact r.stack | exact r.destination | exact r.cursor | exact r.count | exact r.left | exact r.right

theorem Decompressed.rejected (d : Decompressed o i k p s) {err : BlsError}
    (invalid : G2.uncompress k = .error err) :
    Rejected o (tested s) := by
  obtain ⟨pos,r,m⟩ := d.checked
  rw [if_neg (d.data.reject invalid)] at pos
  exact ⟨pos,r.stack,by rw [m];exact d.data.acc.stable⟩

theorem Decompressed.adding (d : Decompressed o i k p s)
    (valid : G2.uncompress k = .ok q) :
    Adding o i p q (tested s) := by
  obtain ⟨pos,r,m⟩ := d.checked
  obtain ⟨zero,args⟩ := d.data.accept valid
  rw [if_pos zero] at pos
  exact ⟨⟨pos,r⟩,by rw [m];exact args⟩

theorem Added.next (v : Placed o) (a : Added o i p s)
    (cur : (header o).Cursor o.mem i k tail) :
    match tail with
    | [] => Compressing o p (rotate s)
    | j::ks => RoundReady o (i+1) (j::ks) p (rotate s) := by
  have r := rotate_effect v.input cur a.position.regs a.position.pc
  have acc : Accumulator (layoutAt o) (savedMemory o) (i+1) p (rotate s).mem := by
    rw [r.memory];exact a.acc
  have pc := r.pc
  cases tail with
  | nil =>
    have eq : (header o).count = i+1 := cur.size
    change Compressing o p (rotate s)
    constructor
    · rw [eq]
      exact ⟨pc,r.regs⟩
    · rw [eq];exact acc
  | cons j ks =>
    exact ⟨⟨pc,r.regs⟩,cur.next.suffix,acc⟩

#print axioms RoundReady.start
#print axioms RoundReady.current
#print axioms Decompressed.checked
#print axioms Decompressed.rejected
#print axioms Decompressed.adding
#print axioms Added.next

end Crypto.BlsAggregate.RISCV64
