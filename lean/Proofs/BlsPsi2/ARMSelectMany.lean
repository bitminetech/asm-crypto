import Proofs.BlsPsi2.ARMPlatform
import Proofs.BlsPsi2.ARMLoop

namespace Crypto.BlsPsi2.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite writeWords_canRead writeWords_word)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsG1Double (later_read)

def selectMany (s : State) : Nat → State
  | 0 => s
  | n+1 => runDecoded selection (selectMany s n)

def selected (s : State) (finite : Bool) (i : Nat) : Address :=
  s.mem.read64 ((if finite then s.readReg64 .x14 else s.readReg64 .x13)+BitVec.ofNat 64 (8*i))

structure RegionPermits (s : State) : Prop where
  dst : (copiedRegion (s.readReg64 .x13) 12).Valid
  src : (copiedRegion (s.readReg64 .x14) 12).Valid
  separate : (copiedRegion (s.readReg64 .x13) 12).Disjoint (copiedRegion (s.readReg64 .x14) 12)
  old : ∀ i < 12, s.mem.canRead (s.readReg64 .x13+BitVec.ofNat 64 (8*i)) 8 = true
  new : ∀ i < 12, s.mem.canRead (s.readReg64 .x14+BitVec.ofNat 64 (8*i)) 8 = true
  write : ∀ i < 12, s.mem.canWrite (s.readReg64 .x13+BitVec.ofNat 64 (8*i)) 8 = true

structure SelectedMany (s t : State) (finite : Bool) (n : Nat) : Prop where
  pc : t.pc = if n = 6 then s.pc+44#64 else s.pc
  cnt : t.readReg64 .x15 = BitVec.ofNat 64 (6-n)
  mem : t.mem = writeWords s.mem (s.readReg64 .x13) (selected s finite) (2*n)
  stack : t.sp = s.sp
  active : t.status = s.status
  dst : t.readReg64 .x13 = s.readReg64 .x13+BitVec.ofNat 64 (8*(2*n))
  src : t.readReg64 .x14 = s.readReg64 .x14+BitVec.ofNat 64 (8*(2*n))
  mask : t.readReg64 .x20 = s.readReg64 .x20
  point : t.readReg64 .x19 = s.readReg64 .x19
  platform : PlatformFrame s t

private theorem add_word (p : Address) (i j : Nat) :
    (p+BitVec.ofNat 64 (8*i))+BitVec.ofNat 64 (8*j) = p+BitVec.ofNat 64 (8*(i+j)) := by
  rw [Nat.mul_add,BitVec.ofNat_add,BitVec.add_assoc]

theorem iteration_permits {s t : State} {finite : Bool} {n : Nat} (rights : RegionPermits s)
    (wrote : SelectedMany s t finite n) (room : n < 6) : SelectPermits t := by
  have addr (j : Nat) : t.readReg64 .x13+BitVec.ofNat 64 (8*j) =
      s.readReg64 .x13+BitVec.ofNat 64 (8*(2*n+j)) := by rw [wrote.dst,add_word]
  have other (j : Nat) : t.readReg64 .x14+BitVec.ofNat 64 (8*j) =
      s.readReg64 .x14+BitVec.ofNat 64 (8*(2*n+j)) := by rw [wrote.src,add_word]
  have read0 (j : Nat) (inside : j < 2) :
      t.mem.canRead (t.readReg64 .x13+BitVec.ofNat 64 (8*j)) 8 = true := by
    rw [wrote.mem,addr]
    exact writeWords_canRead _ _ _ _ _ _ (rights.old _ (by omega))
  have read1 (j : Nat) (inside : j < 2) :
      t.mem.canRead (t.readReg64 .x14+BitVec.ofNat 64 (8*j)) 8 = true := by
    rw [wrote.mem,other]
    exact writeWords_canRead _ _ _ _ _ _ (rights.new _ (by omega))
  have writes (j : Nat) (inside : j < 2) :
      t.mem.canWrite (t.readReg64 .x13+BitVec.ofNat 64 (8*j)) 8 = true := by
    rw [wrote.mem,addr,writeWords_canWrite]
    exact rights.write _ (by omega)
  have strip (x : Address) : x+BitVec.ofNat 64 (8*0) = x := BitVec.add_zero _
  exact ⟨by simpa only [strip] using read0 0 (by decide),read0 1 (by decide),
    by simpa only [strip] using read1 0 (by decide),read1 1 (by decide),
    by simpa only [strip] using writes 0 (by decide),writes 1 (by decide)⟩

private theorem next_word_memory {s t : State} {finite : Bool} {n : Nat} (rights : RegionPermits s)
    (wrote : SelectedMany s t finite n) (room : n < 6) (j : Nat) (within : j < 2) :
    t.mem.read64 ((if finite then t.readReg64 .x14 else t.readReg64 .x13)+BitVec.ofNat 64 (8*j)) =
      selected s finite (2*n+j) := by
  let chosen := if finite then s.readReg64 .x14 else s.readReg64 .x13
  have valid : (copiedRegion chosen 12).Valid := by
    unfold chosen
    split <;> first | exact rights.src | exact rights.dst
  have apart : s.readReg64 .x13 = chosen ∨
      (copiedRegion (s.readReg64 .x13) 12).Disjoint (copiedRegion chosen 12) := by
    unfold chosen
    split
    · exact .inr rights.separate
    · exact .inl rfl
  have start : (if finite then t.readReg64 .x14 else t.readReg64 .x13) =
      chosen+BitVec.ofNat 64 (8*(2*n)) := by
    unfold chosen
    split <;> first | exact wrote.src | exact wrote.dst
  rw [wrote.mem,start,add_word]
  exact later_read s.mem (s.readReg64 .x13) chosen (selected s finite) (2*n) (2*n+j) 12
    rights.dst valid apart (by omega) (by omega)

set_option maxRecDepth 18000 in
theorem select_many {s : State} (rights : RegionPermits s) (finite : Bool) (mask : s.readReg64 .x20 = finiteMask finite)
    (count : s.readReg64 .x15 = 6#64) (n : Nat) (small : n ≤ 6) :
    SelectedMany s (selectMany s n) finite n := by
  induction n with
  | zero => exact ⟨rfl,count,rfl,rfl,rfl,(BitVec.add_zero _).symm,(BitVec.add_zero _).symm,rfl,rfl,Crypto.AES128CTR.ARM64.RegisterFrame.refl _ _⟩
  | succ n ih =>
    let t := selectMany s n
    have old : SelectedMany s t finite n := ih (by omega)
    have step := iteration t finite (old.mask.trans mask) (6-n) (by omega) (by omega) old.cnt
      (iteration_permits rights old (by omega))
    have advance : 2*(n+1) = (2*n+1)+1 := by omega
    change SelectedMany s (runDecoded selection t) finite (n+1)
    refine ⟨?_,?_,?_,step.stack.trans old.stack,step.active.trans old.active,?_ ,?_,
      step.mask.trans old.mask,step.point.trans old.point,old.platform.trans step.platform⟩
    · rw [step.next,old.pc,if_neg (by omega : n ≠ 6)]
      by_cases endNow : n+1 = 6
      · rw [if_pos endNow,if_pos (by omega : 6-n = 1)]
      · rw [if_neg endNow,if_neg (by omega : 6-n ≠ 1)]
    · rw [step.counter,show 6-n-1 = 6-(n+1) by omega]
    · have fst := next_word_memory rights old (by omega) 0 (by decide)
      have snd := next_word_memory rights old (by omega) 1 (by decide)
      simp only [Nat.add_zero,show BitVec.ofNat 64 (8*0) = 0#64 by rfl,BitVec.add_zero] at fst
      rw [step.memory,fst,snd,old.mem,old.dst,advance,writeWords,writeWords]
      rw [show 8*(2*n+1) = 8*(2*n)+8 by omega,BitVec.ofNat_add,BitVec.add_assoc]
    · rw [step.dst,old.dst,show 2*(n+1) = 2*n+2 by omega]
      exact add_word (s.readReg64 .x13) (2*n) 2
    · rw [step.src,old.src,show 2*(n+1) = 2*n+2 by omega]
      exact add_word (s.readReg64 .x14) (2*n) 2

end Crypto.BlsPsi2.ARM64
