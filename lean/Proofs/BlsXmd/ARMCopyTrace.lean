import Proofs.BlsXmd.ARMFragments

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000
namespace Crypto.BlsXmd.ARM64

open Arm64 (Reg State Instr Memory)
open Crypto.ARM64.Imported

open Crypto.HMACSHA256.ARM64 (programAt decodedEvents)
open Crypto.Poly1305.ARM64 (Replay localInstruction)

def copyCode (dst : Bool) : Nat → List Instr
  | 0 => [skip]
  | i+1 => copyCode dst i ++ cycle dst

def copyEvents (pc sp src dest : Address) (n : Nat) : Nat → List InstructionObservation
  | 0 => [⟨pc,pc + (if 0 = n then 20 else 4),sp,sp,[]⟩]
  | i+1 => copyEvents pc sp src dest n i ++
      byteEvents (pc+4) sp (addr src i) (addr dest i) (i+1 == n)

theorem copy_allowed (dst : Bool) (i : Nat) : (copyCode dst i).all localInstruction = true := by
  induction i with
  | zero => rfl
  | succ i ih => rw [copyCode,List.all_append,ih,cycle_local];rfl

theorem event_count (pc sp src dest : Address) (n i : Nat) :
    (copyEvents pc sp src dest n i).length = 1 + 4*i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [copyEvents,List.length_append,ih]
    change 1 + 4*i + 4 = _
    omega

variable {s : State} {n : Nat} {base : Address}

theorem copy_replay (image : Image) (site : CopySite) (args : CopyArgs site.tag s n)
    (pc : s.pc = addr base site.offset)
    (loaded : (programAt (routine image) base).CodeLoaded s.mem)
    (live : s.status = .Running) (i : Nat) (limit : i ≤ n) :
    Replay (programAt (routine image) base) s (copyCode site.tag i)
      (copyEvents s.pc s.sp (s.readReg64 (source site.tag)) (s.readReg64 .x10) n i)
      (copied site.tag s i) := by
  induction i with
  | zero =>
    have start : runDecoded [skip] s = copied site.tag s 0 := guard_step s
    have replay := fragment (copy_sites image site).1 pc loaded
      (by rw [start,(copy_prefix args 0 limit).live,live])
    rw [guard_event,show guardState s = copied site.tag s 0 from rfl,
      (copy_prefix args 0 limit).pc,start] at replay
    exact replay
  | succ i ih =>
    have done := ih (by omega)
    have prev := copy_prefix args i (by omega)
    have ready := prev.ready args limit
    have here : (copied site.tag s i).pc = addr base (site.offset+4) := by
      rw [prev.pc,if_neg (by omega : i ≠ n),pc,addr,addr,BitVec.ofNat_add,BitVec.add_assoc]
      rfl
    have still := done.keeps_code (copy_allowed _ _) loaded
    have pass := cycle_step _ _ ready
    have more := fragment (copy_sites image site).2 here still (by
      rw [pass,(cycle_effect _ _).live,prev.live,live])
    have atEnd : ((copied site.tag s i).readReg64 .x12 == 1#64) = (i+1 == n) := by
      rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq,prev.last args limit]
    rw [pass,cycle_events _ _ ready,atEnd,prev.pc,if_neg (by omega : i ≠ n),
      prev.stack,prev.src,prev.dest] at more
    exact done.append more

theorem copy_exact (image : Image) (site : CopySite) (args : CopyArgs site.tag s n)
    (pc : s.pc = addr base site.offset)
    (loaded : (programAt (routine image) base).CodeLoaded s.mem)
    (live : s.status = .Running) :
    ∃ out events, Replay (programAt (routine image) base) s (copyCode site.tag n) events out ∧
      Prefix site.tag s out n n ∧ events.length = 1 + 4*n ∧
      events = copyEvents s.pc s.sp (s.readReg64 (source site.tag)) (s.readReg64 .x10) n n := by
  exact ⟨_,_,copy_replay image site args pc loaded live n (Nat.le_refl _),
    copy_prefix args n (Nat.le_refl _),event_count _ _ _ _ _ _,rfl⟩

#print axioms copy_allowed
#print axioms event_count
#print axioms copy_replay
#print axioms copy_exact

end Crypto.BlsXmd.ARM64
