import Proofs.BlsAggregate.X86Rotate
import Proofs.BlsAggregate.X86Saved
import Proofs.BlsAggregate.Accumulator

set_option maxRecDepth 20000
set_option maxHeartbeats 2700000
namespace Crypto.BlsAggregate.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open EthLib.Cryptography.Bls (G1 G2 BLSSignature BlsError)

def savedMemory (o : Cpu) := byteView (Crypto.HMACSHA256.X86_64.pushedMemory o 6)
def entries (o : Cpu) := (header o).signatures (byteView o.mem)

structure Position (o : Cpu) (i : Nat) (off : Nat) (s : Cpu) : Prop where
  pc : s.rip = o.rip + BitVec.ofNat 64 off
  regs : Registers o i (side i) s
  live : s.ms = none

structure RoundReady (o : Cpu) (i : Nat) (ks : Signatures) (p : G2) (s : Cpu) : Prop where
  position : Position o i 354 s
  suffix : (entries o).drop i = ks
  acc : Accumulator (layoutAt o) (savedMemory o) i p (byteView s.mem)

structure Decompressed (o : Cpu) (i : Nat) (k : BLSSignature) (p : G2) (s : Cpu) : Prop where
  position : Position o i 370 s
  data : Parsed (layoutAt o) (savedMemory o) i p k (byteView s.mem) (s.regs.get .rax)

structure Adding (o : Cpu) (i : Nat) (p q : G2) (s : Cpu) : Prop where
  position : Position o i 375 s
  data : Operands (layoutAt o) (savedMemory o) i p q (byteView s.mem)

structure Added (o : Cpu) (i : Nat) (p : G2) (s : Cpu) : Prop where
  position : Position o i 394 s
  acc : Accumulator (layoutAt o) (savedMemory o) (i+1) p (byteView s.mem)

structure Compressing (o : Cpu) (p : G2) (s : Cpu) : Prop where
  position : Position o (header o).count 407 s
  acc : Accumulator (layoutAt o) (savedMemory o) (header o).count p (byteView s.mem)

structure Rejected (o s : Cpu) : Prop where
  pc : s.rip = o.rip + 433#64
  stack : s.regs.get .rsp = (layoutAt o).low
  stable : Preserves (layoutAt o) (savedMemory o) (byteView s.mem)
  live : s.ms = none

variable {o s t : Cpu} {i : Nat} {p q : G2} {k : BLSSignature} {tail : Signatures}

theorem RoundReady.start (v : Placed o) (lit : literal (byteView o.mem) (oneLiteral o.rip).base)
    (capt : Captured o s) (a : PreparedState o s t) :
    RoundReady o 0 (entries o) G1.zero t := by
  have value := a.memory
  rw [capt.memory] at value
  obtain ⟨stable,acc⟩ := started o v lit _ value
  exact ⟨⟨a.pc,a.regs,a.live⟩,rfl,stable,acc⟩

theorem RoundReady.current (v : Placed o) (r : RoundReady o i (k::tail) p s) :
    (header o).signatureAt (byteView s.mem) i = k :=
  (saved_frame o v.good).read v r.acc.stable ⟨r.suffix⟩

def tested (s : Cpu) := execute gate s

theorem Decompressed.checked (d : Decompressed o i k p s)
    (target : canonical (o.rip + 433#64) = true)
    : (tested s).rip = o.rip + (if s.regs.get .rax = 0#64 then 375#64 else 433#64) ∧
      Registers o i (side i) (tested s) ∧ (tested s).mem = s.mem ∧ (tested s).ms = none := by
  have atPC := d.position.pc
  have r := d.position.regs
  have b := branch s d.position.live (by rw [atPC,BitVec.add_assoc]; exact target)
  rw [tested]
  refine ⟨?_,?_,b.mem,b.live⟩
  · rw [b.pc,atPC]
    split <;> rw [BitVec.add_assoc] <;> rfl
  · constructor <;> simp only [b.regs]
    all_goals first | exact r.stack | exact r.destination | exact r.cursor | exact r.count | exact r.left | exact r.right

theorem Decompressed.rejected (d : Decompressed o i k p s) {err : BlsError}
    (invalid : G2.uncompress k = .error err) (target : canonical (o.rip + 433#64) = true) :
    Rejected o (tested s) := by
  obtain ⟨pos,r,m,l⟩ := d.checked target
  rw [if_neg (d.data.reject invalid)] at pos
  exact ⟨pos,r.stack,by rw [m];exact d.data.acc.stable,l⟩

theorem Decompressed.adding (d : Decompressed o i k p s)
    (valid : G2.uncompress k = .ok q) (target : canonical (o.rip + 433#64) = true) :
    Adding o i p q (tested s) := by
  obtain ⟨pos,r,m,l⟩ := d.checked target
  obtain ⟨zero,args⟩ := d.data.accept valid
  rw [if_pos zero] at pos
  exact ⟨⟨pos,r,l⟩,by rw [m];exact args⟩

theorem Added.next (v : Placed o) (a : Added o i p s)
    (cur : (header o).Cursor (byteView o.mem) i k tail) (target : canonical (o.rip + 354#64) = true) :
    match tail with
    | [] => Compressing o p (rotate s)
    | j::ks => RoundReady o (i+1) (j::ks) p (rotate s) := by
  have r := rotate_effect v.input cur a.position.regs a.position.pc a.position.live target
  have acc : Accumulator (layoutAt o) (savedMemory o) (i+1) p (byteView (rotate s).mem) := by
    rw [r.memory];exact a.acc
  have pc := r.pc
  cases tail with
  | nil =>
    have eq : (header o).count = i+1 := cur.size
    change Compressing o p (rotate s)
    constructor
    · rw [eq]
      exact ⟨pc,r.regs,r.live⟩
    · rw [eq];exact acc
  | cons j ks =>
    exact ⟨⟨pc,r.regs,r.live⟩,cur.next.suffix,acc⟩

#print axioms RoundReady.start
#print axioms RoundReady.current
#print axioms Decompressed.checked
#print axioms Decompressed.rejected
#print axioms Decompressed.adding
#print axioms Added.next

end Crypto.BlsAggregate.X86_64
