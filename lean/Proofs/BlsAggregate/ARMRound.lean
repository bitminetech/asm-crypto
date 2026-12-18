import Proofs.BlsAggregate.ARMRotate
import Proofs.BlsAggregate.ARMSaved
import Proofs.BlsAggregate.Accumulator

set_option maxRecDepth 20000
set_option maxHeartbeats 2700000
namespace Crypto.BlsAggregate.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (run_append)
open EthLib.Cryptography.Bls (G1 G2 BLSSignature BlsError)

def savedMemory (o : State) := Crypto.HMACSHA256.ARM64.frameMem o 96#64
def entries (o : State) := (header o).signatures o.mem

structure Position (o : State) (i : Nat) (off : Nat) (s : State) : Prop where
  pc : s.pc = o.pc + BitVec.ofNat 64 off
  regs : Registers o i (side i) s
  live : s.status = .Running

structure RoundReady (o : State) (i : Nat) (ks : Signatures) (p : G2) (s : State) : Prop where
  position : Position o i 188 s
  suffix : (entries o).drop i = ks
  acc : Accumulator (layoutAt o) (savedMemory o) i p s.mem

structure Decompressed (o : State) (i : Nat) (k : BLSSignature) (p : G2) (s : State) : Prop where
  position : Position o i 200 s
  data : Parsed (layoutAt o) (savedMemory o) i p k s.mem (s.readReg64 .x0)

structure Adding (o : State) (i : Nat) (p q : G2) (s : State) : Prop where
  position : Position o i 204 s
  data : Operands (layoutAt o) (savedMemory o) i p q s.mem

structure Added (o : State) (i : Nat) (p : G2) (s : State) : Prop where
  position : Position o i 220 s
  acc : Accumulator (layoutAt o) (savedMemory o) (i+1) p s.mem

structure Compressing (o : State) (p : G2) (s : State) : Prop where
  position : Position o (header o).count 244 s
  acc : Accumulator (layoutAt o) (savedMemory o) (header o).count p s.mem

structure Rejected (o s : State) : Prop where
  pc : s.pc = o.pc + 272#64
  stack : s.sp = (layoutAt o).low
  stable : Preserves (layoutAt o) (savedMemory o) s.mem
  live : s.status = .Running

variable {o s t : State} {i : Nat} {p q : G2} {k : BLSSignature} {tail : Signatures}

theorem RoundReady.start (v : Placed o) (lit : literal o.mem (oneLiteral o.pc).base)
    (capt : Captured o s) (a : PreparedState o s t) (live : o.status = .Running) :
    RoundReady o 0 (entries o) G1.zero t := by
  have value := a.memory
  rw [capt.memory] at value
  obtain ⟨stable,acc⟩ := started o v lit _ value
  exact ⟨⟨a.pc,a.regs,a.live.trans live⟩,rfl,stable,acc⟩

theorem RoundReady.current (v : Placed o) (r : RoundReady o i (k::tail) p s) :
    (header o).signatureAt s.mem i = k :=
  (saved_frame o v.good).read v r.acc.stable ⟨r.suffix⟩

def tested (s : State) := runDecoded gate s

theorem Decompressed.checked (d : Decompressed o i k p s)
    : (tested s).pc = o.pc + (if s.readReg64 .x0 = 0#64 then 204#64 else 272#64) ∧
      Registers o i (side i) (tested s) ∧ (tested s).mem = s.mem ∧ (tested s).status = .Running := by
  have atPC := d.position.pc
  have r := d.position.regs
  rw [tested,branch]
  refine ⟨?_,⟨r.stack,r.destination,r.cursor,r.count,r.left,r.right⟩,rfl,d.position.live⟩
  change s.pc + (if s.readReg64 .x0 = 0#64 then 4#64 else 72#64) = _
  rw [atPC]
  split <;> rw [BitVec.add_assoc] <;> rfl

theorem Decompressed.rejected (d : Decompressed o i k p s) {err : BlsError}
    (invalid : G2.uncompress k = .error err) :
    Rejected o (tested s) := by
  obtain ⟨pos,r,m,l⟩ := d.checked
  rw [if_neg (d.data.reject invalid)] at pos
  exact ⟨pos,r.stack,by rw [m];exact d.data.acc.stable,l⟩

theorem Decompressed.adding (d : Decompressed o i k p s)
    (valid : G2.uncompress k = .ok q) :
    Adding o i p q (tested s) := by
  obtain ⟨pos,r,m,l⟩ := d.checked
  obtain ⟨zero,args⟩ := d.data.accept valid
  rw [if_pos zero] at pos
  exact ⟨⟨pos,r,l⟩,by rw [m];exact args⟩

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
      exact ⟨pc,r.regs,r.live.trans a.position.live⟩
    · rw [eq];exact acc
  | cons j ks =>
    exact ⟨⟨pc,r.regs,r.live.trans a.position.live⟩,cur.next.suffix,acc⟩

#print axioms RoundReady.start
#print axioms RoundReady.current
#print axioms Decompressed.checked
#print axioms Decompressed.rejected
#print axioms Decompressed.adding
#print axioms Added.next

end Crypto.BlsAggregate.ARM64
