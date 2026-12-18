import Proofs.BlsXmd.RISCVCopy

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
namespace Crypto.BlsXmd.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access Instruction Width Branch Memory)
open Crypto.Poly1305.RISCV64 (Op checkFragment fragment_replay Replay execute CodeGrants
  loaded DataGrants)
open Crypto.HMACSHA256.RISCV64 (enterCode returnCode enteredFrame restoredFrame)

open Crypto.Poly1305.RISCV64 (observations dataEvents data_grants_of_events)
open Crypto.RISCV64 (reg_zero reg_put reg_write memory_write pc_write reg_advance pc_advance)
open Crypto.BlsXmd.ARM64 (addr addr_add addr_ne addr_succ Writes Holds)
open Crypto.ARM64.Imported (canRead_write8 canWrite_write8 perm_write8 cells_write8_outside read8_write8)


variable {bytes : List (Array UInt8)} {base : Addr} {s t u : CPU} {ops : List Op}
  {events trace : Events} {off i n : Nat} {dst : Bool}

def copyEvents (pc src dest : Addr) : Nat → Events
  | 0 => [[.fetch pc 4]]
  | i+1 => copyEvents pc src dest i ++ byteEvents (pc+4) (addr src i) (addr dest i)

theorem event_count (pc src dest : Addr) (i : Nat) :
    (copyEvents pc src dest i).length = 1+6* i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [copyEvents,List.length_append,ih]
    change 1+6* i+6 = _
    omega

theorem byte_permitted (prev : Prefix dst s t n i) (args : CopyArgs dst s n) (hi : i < n) :
    Permitted t (byteEvents t.pc (t.reg (source dst)) (t.reg 6)) := by
  obtain ⟨a,b⟩ := prev.ready args hi
  intro e h
  change e ∈ [Access.read (t.reg (source dst)) .byte,Access.write (t.reg 6) .byte] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · simpa [Access.permitted,Width.bytes,Nat.mod_one] using a
  · simpa [Access.permitted,Width.bytes,Nat.mod_one] using b

theorem copy_replay (image : Image) (site : CopySite) (args : CopyArgs site.tag s n)
    (pc : s.pc = addr base site.offset) (loaded : Ready image.chunks base s)
    (i : Nat) (limit : i ≤ n) :
    Local image.chunks base s (copyEvents s.pc (s.reg (source site.tag)) (s.reg 6#5) i)
      (copied site.tag s i) := by
  induction i with
  | zero =>
    exact fragment (copy_exact image site).1 pc loaded (guard_step s) rfl
      (by intro e hit;change e ∈ ([] : List Access) at hit;contradiction)
  | succ i ih =>
    have first := ih (by omega)
    have prev := copy_prefix args i (by omega)
    let t := copied site.tag s i
    have pos : t.pc = addr base (site.offset+4) := by
      rw [show t.pc = _ from prev.pc,if_neg (by omega : i ≠ n),pc,addr,addr,
        BitVec.ofNat_add,BitVec.add_assoc];rfl
    have last := fragment (copy_exact image site).2 pos (loaded.keep first)
      (cycle_step site.tag t) (byte_events site.tag t) (byte_permitted prev args limit)
    have obs : byteEvents t.pc (t.reg (source site.tag)) (t.reg 6) =
        byteEvents (s.pc+4) (fromAddr site.tag s i) (toAddr s i) := by
      erw [show t.pc = _ from prev.pc,if_neg (by omega : i ≠ n),prev.src,prev.dest]
    rw [obs] at last
    exact first.append last

#print axioms event_count
#print axioms byte_permitted
#print axioms copy_replay

end Crypto.BlsXmd.RISCV64
