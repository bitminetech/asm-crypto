import Proofs.KzgVerifyCellKzgProofBatch.X86PacketCycle
import Proofs.KzgVerifyCellKzgProofBatch.X86PacketVector

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 28000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Packing
open X86 Crypto.Baseline
open Blocks (Context Installed)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Crypto.ChaCha20.X86_64 (execute accessed)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Sum.VectorCopy (Walk)
open Crypto.Kzg.ShiftVals.X86_64
open private copyPair copy_pair_memory from Proofs.KzgShiftVals.X86Copy

open Crypto.X86_64 (Event)

def copied (s : Cpu) : Nat → Cpu
  | 0 => s
  | n+1 => turn (copied s n)

def log (s : Cpu) : Nat → List Event
  | 0 => []
  | n+1 => log s n ++ Native.eventsFor cycle (copied s n)

structure Transfer (c : Context) (s : Cpu) : Prop where
  pc : s.rip = c.base + 1858#64
  live : s.ms = none
  canonicalPC : canonical s.rip = true
  image : Installed c s
  count : s.regs.get .r9 = 0
  rights : ∀ i < 18, Native.Rights c.auth (copied s i) cycle
  separate : Separate (s.regs.get .rsi) (s.regs.get .rdi) 18

structure Cursor (s t : Cpu) (n : Nat) : Prop where
  keep : Arrays.Keep s t
  live : t.ms = none
  pc : t.rip = s.rip + (if n < 18 then 0#64 else 21#64)
  fromReg : t.regs.get .rsi = s.regs.get .rsi
  toReg : t.regs.get .rdi = s.regs.get .rdi
  counter : t.regs.get .r9 = BitVec.ofNat 64 (8*n)
  memory : byteView t.mem = copyWords (byteView s.mem) (s.regs.get .rdi) (s.regs.get .rsi) n

variable {s t : Cpu} {c : Context} {n : Nat}

theorem Transfer.cursor (h : Transfer c s) (n : Nat) (fit : n ≤ 18) :
    Cursor s (copied s n) n := by
  induction n with
  | zero => exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,h.live,by simp [copied],rfl,rfl,h.count,rfl⟩
  | succ n ih =>
    have prev := ih (by omega)
    have pc := prev.pc
    rw [if_pos (by omega),BitVec.add_zero] at pc
    obtain ⟨keep,a,b,k,m,step⟩ := turn_effect _ prev.live (by rw [pc]; exact h.canonicalPC)
    rw [copied]
    refine ⟨prev.keep.trans keep,keep.2.2.2.2.2.2.2.trans prev.live,?_,
      a.trans prev.fromReg,b.trans prev.toReg,?_,?_⟩
    · rw [step,pc,prev.counter,← show BitVec.ofNat 64 8 = 8#64 from rfl,
        ← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      split <;> split <;> first | rfl | omega
    · rw [k,prev.counter,Nat.mul_succ,BitVec.ofNat_add]
    · rw [m,wordAt,wordAt,prev.toReg,prev.fromReg,prev.counter]
      exact h.separate.step (by omega) prev.memory

theorem Transfer.run (h : Transfer c s) (n : Nat) (fit : n ≤ 18) :
    Path c s (log s n) (copied s n) ∧ (log s n).length = 5*n := by
  induction n with
  | zero => exact ⟨.nil _,rfl⟩
  | succ n ih =>
    obtain ⟨path,size⟩ := ih (by omega)
    have pc := (h.cursor n (by omega)).pc
    rw [if_pos (by omega),BitVec.add_zero,h.pc] at pc
    obtain ⟨_,tail,len,rfl⟩ := Native.replay_sequence (off := 1858) (ops := cycle)
      (cycle_linked c.adx) pc c.text (path.keeps_code c.text h.image) (h.rights n fit)
    rw [log,copied,List.length_append,size,len,Nat.mul_succ]
    exact ⟨path.append tail,rfl⟩

theorem Transfer.paired (h : Transfer c s) (g : Transfer c t)
    (a : s.regs.get .rsi = t.regs.get .rsi) (b : s.regs.get .rdi = t.regs.get .rdi)
    (n : Nat) (fit : n ≤ 18) : log s n = log t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have p := h.cursor n (by omega)
    have q := g.cursor n (by omega)
    rw [log,log,ih (by omega),turn_trace _ _ p.live q.live (by rw [p.pc,q.pc,h.pc,g.pc])
      (by rw [p.fromReg,q.fromReg,a]) (by rw [p.toReg,q.toReg,b]) (by rw [p.counter,q.counter])]

#print axioms Transfer.cursor
#print axioms Transfer.run
#print axioms Transfer.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Packing
