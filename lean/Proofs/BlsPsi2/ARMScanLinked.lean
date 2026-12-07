import Proofs.BlsPsi2.ARMPlatform
import Proofs.BlsPsi2.ARMScan
import Proofs.BlsPsi2.ARMLinked

namespace Crypto.BlsPsi2.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)

def gatherMany (s : State) : Nat → State
  | 0 => s
  | n+1 => gatherEffect (gatherMany s n)

def scanEvents (pc sp src : Address) : Nat → List InstructionObservation
  | 0 => []
  | n+1 => scanEvents pc sp src n ++ gatherEvents (pc+BitVec.ofNat 64 (12*n))
      sp (src+BitVec.ofNat 64 (16*n))

def scanned (s : State) : Nat → BitVec 64
  | 0 => s.readReg64 .x9
  | n+1 => (scanned s n ||| s.mem.read64 (s.readReg64 .x12+BitVec.ofNat 64 (16*n))) |||
      s.mem.read64 (s.readReg64 .x12+BitVec.ofNat 64 (16*n)+8#64)

structure Gathered (s t : State) (n : Nat) : Prop where
  pc : t.pc = s.pc+BitVec.ofNat 64 (12*n)
  sp : t.sp = s.sp
  src : t.readReg64 .x12 = s.readReg64 .x12+BitVec.ofNat 64 (16*n)
  accumulator : t.readReg64 .x9 = scanned s n
  mem : t.mem = s.mem
  active : t.status = s.status
  platform : PlatformFrame s t
  keeps : ∀ r, r ≠ .x9 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → t.readReg64 r = s.readReg64 r

private theorem scaled_succ (x : Address) (k n : Nat) :
    x+BitVec.ofNat 64 (k*n)+BitVec.ofNat 64 k = x+BitVec.ofNat 64 (k*(n+1)) := by
  rw [Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]

theorem gathered (s : State) (n : Nat) : Gathered s (gatherMany s n) n := by
  induction n with
  | zero => exact ⟨(BitVec.add_zero _).symm,rfl,(BitVec.add_zero _).symm,rfl,rfl,rfl,Crypto.AES128CTR.ARM64.RegisterFrame.refl _ _,fun _ _ _ _ _ => rfl⟩
  | succ n old =>
    let t := gatherMany s n
    change Gathered s (gatherEffect t) (n+1)
    refine ⟨?_,old.sp,?_,?_,old.mem,old.active,?_,?_⟩
    · change t.pc+12#64 = _
      rw [old.pc]
      exact scaled_succ _ 12 n
    · have move : (gatherEffect t).readReg64 .x12 = t.readReg64 .x12+16#64 := by
        simp (config := {decide := true}) [gatherEffect,State.readReg64,State.writeReg64,
          State.setPC,RegFile.read,RegFile.write,Reg.x9,Reg.x10,Reg.x11,Reg.x12]
      rw [move,old.src]
      exact scaled_succ _ 16 n
    · have acc : (gatherEffect t).readReg64 .x9 =
          (t.readReg64 .x9 ||| t.mem.read64 (t.readReg64 .x12)) |||
            t.mem.read64 (t.readReg64 .x12+8#64) := by
        simp (config := {decide := true}) [gatherEffect,State.readReg64,State.writeReg64,
          State.setPC,RegFile.read,RegFile.write,Reg.x9]
      rw [acc,old.accumulator,old.mem,old.src]
      rfl
    · apply old.platform.trans
      refine platform_of_x18 ?_ rfl rfl rfl
      change (gatherEffect t).readReg64 .x18 = t.readReg64 .x18
      simp (config := {decide := true}) [gatherEffect,State.readReg64,State.writeReg64,State.setPC,
          RegFile.read,RegFile.write,Reg.x9,Reg.x10,Reg.x11,Reg.x12,Reg.x18]
    · intro r h9 h10 h11 h12
      have unchanged : (gatherEffect t).readReg64 r = t.readReg64 r := by
        cases r <;> simp_all (config := {decide := true}) [gatherEffect,State.readReg64,
          State.writeReg64,State.setPC,RegFile.read,RegFile.write,Reg.x9,Reg.x10,Reg.x11,Reg.x12]
      exact unchanged.trans (old.keeps r h9 h10 h11 h12)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem scan_linked {base : Address} {s : State} (entry : s.pc = base+44#64)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running)
    (rights : ∀ (i : Fin 6),
      s.mem.canRead (s.readReg64 .x12+BitVec.ofNat 64 (Nat.mul 16 (Fin.val i))) 8 = true ∧
      s.mem.canRead (s.readReg64 .x12+BitVec.ofNat 64 (Nat.mul 16 (Fin.val i))+8#64) 8 = true)
    (n : Nat) (fits : n ≤ 6) :
    LinkedExecution (imageAt base) s (scanEvents s.pc s.sp (s.readReg64 .x12) n) (gatherMany s n) := by
  induction n with
  | zero => exact .nil s live
  | succ n ih =>
    let t := gatherMany s n
    have early := ih (by omega)
    have progress : Gathered s t n := gathered s n
    let idx : Fin 6 := ⟨n,by omega⟩
    have pc : t.pc = base+BitVec.ofNat 64 (44 + Nat.mul 12 (Fin.val idx)) := by
      rw [progress.pc, entry, BitVec.ofNat_add, BitVec.add_assoc]
      rfl
    have a : t.mem.canRead (t.readReg64 .x12) 8 = true := by
      rw [progress.mem,progress.src]; exact (rights idx).1
    have b : t.mem.canRead (t.readReg64 .x12+8#64) 8 = true := by
      rw [progress.mem,progress.src]; exact (rights idx).2
    have done : (runDecoded gather t).status = .Running := by
      rw [gather_effect t a b]
      exact progress.active.trans live
    obtain ⟨events,path⟩ := fragment_replay (gather_decoded idx) pc (early.keeps_code loaded) done
    have localRun : LinkedExecution (imageAt base) t events (runDecoded gather t) :=
      @replay_linked Image (imageAt base) Image.wrapper t (runDecoded gather t) gather events path
        (checkStraightLine_permitted (gather_decoded idx))
    rw [path.decoded_events,gather_events t a b,progress.pc,progress.sp,progress.src,
      gather_effect t a b] at localRun
    exact early.append localRun

end Crypto.BlsPsi2.ARM64
