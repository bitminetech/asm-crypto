import Proofs.BlsPsi2.ARMPlatform
import Proofs.BlsPsi2.ARMNormalizeTrace

namespace Crypto.BlsPsi2.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine checkStraightLine_permitted fragment_replay routineImage)

def storeZeros (s : State) : Nat → State
  | 0 => s
  | n+1 => execute zeroPair (storeZeros s n)

structure Zeros (s t : State) (n : Nat) : Prop where
  pc : t.pc = s.pc+BitVec.ofNat 64 (4*n)
  sp : t.sp = s.sp
  live : t.status = s.status
  platform : PlatformFrame s t
  dst : t.readReg64 .x12 = s.readReg64 .x12+BitVec.ofNat 64 (16*n)
  memory : t.mem = writeWords s.mem (s.readReg64 .x12) (fun _ => 0#64) (2*n)

private theorem zero_offset (p : Address) (n j : Nat) :
    p+BitVec.ofNat 64 (16*n)+BitVec.ofNat 64 (8*j) = p+BitVec.ofNat 64 (8*(2*n+j)) := by
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  congr 2
  omega

theorem two_zero_rights {s t : State} {n : Nat} (done : Zeros s t n)
    (rights : ∀ i < 6, s.mem.canWrite (s.readReg64 .x12+BitVec.ofNat 64 (8 * i)) 8 = true) (left : n < 3) :
    t.mem.canWrite (t.readReg64 .x12) 8 = true ∧ t.mem.canWrite (t.readReg64 .x12+8#64) 8 = true := by
  have grants (j : Nat) (small : j < 2) : t.mem.canWrite (t.readReg64 .x12+BitVec.ofNat 64 (8*j)) 8 = true := by
    rw [done.memory,done.dst,zero_offset,writeWords_canWrite]
    exact rights _ (by omega)
  exact ⟨by simpa only [show BitVec.ofNat 64 (8*0) = 0#64 from rfl,BitVec.add_zero] using grants 0 (by decide),
    grants 1 (by decide)⟩

attribute [local irreducible] storeZeros in
set_option maxRecDepth 16000 in
theorem zero_many (s : State)
    (rights : ∀ i < 6, s.mem.canWrite (s.readReg64 .x12+BitVec.ofNat 64 (8 * i)) 8 = true)
    (n : Nat) (fits : n ≤ 3) : Zeros s (storeZeros s n) n := by
  induction n with
  | zero =>
    rw [storeZeros]
    exact ⟨(BitVec.add_zero _).symm,rfl,rfl,Crypto.AES128CTR.ARM64.RegisterFrame.refl _ _,(BitVec.add_zero _).symm,rfl⟩
  | succ n ih =>
    let t := storeZeros s n
    have before : Zeros s t n := ih (by omega)
    have grants := two_zero_rights before rights (by omega)
    rw [storeZeros,zero_pair t grants.1 grants.2]
    refine ⟨?_,before.sp,before.live,?_,?_,?_⟩
    · change t.pc+4#64 = _
      rw [before.pc,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
    · rw [← zero_pair t grants.1 grants.2]
      exact before.platform.trans (Crypto.AES128CTR.ARM64.instruction_register_frame keepX18 t zeroPair (by decide +kernel))
    · have changeDst : ((t.writeReg64 .x12 (t.readReg64 .x12+16#64)).setMem
          ((t.mem.write64 (t.readReg64 .x12) 0).write64 (t.readReg64 .x12+8#64) 0)).advancePC.readReg64 .x12 =
          t.readReg64 .x12+16#64 := by
        simp (config := {decide := true}) [State.advancePC,State.setMem,State.readReg64,State.writeReg64,
          RegFile.read,RegFile.write,Reg.x12]
      rw [changeDst,before.dst,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
    · change (t.mem.write64 (t.readReg64 .x12) 0#64).write64 (t.readReg64 .x12+8#64) 0#64 = _
      rw [before.memory,before.dst,show 2*(n+1) = (2*n+1)+1 by omega,writeWords,writeWords]
      have first := zero_offset (s.readReg64 .x12) n 0
      simp only [show BitVec.ofNat 64 (8*0) = 0#64 by rfl,BitVec.add_zero,Nat.add_zero] at first
      rw [first]
      simp only [show 8*(2*n+1) = 8*(2*n)+8 by omega,BitVec.ofNat_add,BitVec.add_assoc]

def zeroStoreEvents (pc sp dst : Address) : Nat → List InstructionObservation
  | 0 => []
  | n+1 =>
    let here := pc+BitVec.ofNat 64 (4*n)
    let ptr := dst+BitVec.ofNat 64 (16*n)
    zeroStoreEvents pc sp dst n ++ [⟨here,here+4#64,sp,sp,[⟨true,ptr,8⟩,⟨true,ptr+8#64,8⟩]⟩]

theorem zero_pair_event (s : State) (a : s.mem.canWrite (s.readReg64 .x12) 8 = true)
    (b : s.mem.canWrite (s.readReg64 .x12+8#64) 8 = true) :
    instructionObservation zeroPair s = ⟨s.pc,s.pc+4#64,s.sp,s.sp,
      [⟨true,s.readReg64 .x12,8⟩,⟨true,s.readReg64 .x12+8#64,8⟩]⟩ := by
  change (⟨s.pc,(execute zeroPair s).pc,s.sp,(execute zeroPair s).sp,_⟩ : InstructionObservation) = _
  rw [zero_pair s a b]
  rfl

theorem zero_site (i : Fin 3) :
    checkStraightLine (routineImage arm64Instructions) (340+4 * i.val) [zeroPair] = true := by
  rcases i with ⟨i,hi⟩
  change checkStraightLine (routineImage arm64Instructions) (340+4 * i) [zeroPair] = true
  interval_cases i <;> clear hi <;> decide +kernel

attribute [local irreducible] storeZeros in
set_option maxRecDepth 18000 in
theorem zero_linked {base : Address} {s : State} (pc : s.pc = base+340#64)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running)
    (rights : ∀ i < 6, s.mem.canWrite (s.readReg64 .x12+BitVec.ofNat 64 (8 * i)) 8 = true)
    (n : Nat) (fits : n ≤ 3) :
    LinkedExecution (imageAt base) s (zeroStoreEvents s.pc s.sp (s.readReg64 .x12) n) (storeZeros s n) := by
  induction n with
  | zero => rw [storeZeros]; exact .nil s live
  | succ n ih =>
    let t := storeZeros s n
    let i : Fin 3 := ⟨n,by omega⟩
    have before := ih (by omega)
    have effects := zero_many s rights n (by omega)
    have grants := two_zero_rights effects rights (by omega)
    have here : t.pc = base+BitVec.ofNat 64 (340+4 * i.val) := by
      rw [show t.pc = _ from effects.pc,pc,BitVec.ofNat_add,BitVec.add_assoc]
    have active : (runDecoded [zeroPair] t).status = .Running := by
      change (execute zeroPair t).status = .Running
      rw [zero_pair t grants.1 grants.2]
      exact effects.live.trans live
    obtain ⟨trace,path⟩ := fragment_replay (zero_site i) here (before.keeps_code loaded) active
    have step : LinkedExecution (imageAt base) t trace (execute zeroPair t) :=
      @replay_linked Image (imageAt base) Image.wrapper t _ [zeroPair] trace path
        (checkStraightLine_permitted (zero_site i))
    have obs : trace = [instructionObservation zeroPair t] := path.decoded_events
    rw [obs,zero_pair_event t grants.1 grants.2,effects.pc,effects.sp,effects.dst] at step
    rw [storeZeros]
    exact before.append step

end Crypto.BlsPsi2.ARM64
