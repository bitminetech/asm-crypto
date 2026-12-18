import Proofs.BlsXmd.RISCVLocal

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

def source (dst : Bool) : Reg := if dst then 22 else 7

def guardState (s : CPU) := {s with pc := if s.reg 28#5 = 0#64 then s.pc+22 else s.pc+4}

theorem guard_step (s : CPU) : execute [skip] s = guardState s := by
  by_cases h : s.reg 28#5 = 0#64
  all_goals simp (config := {decide := true}) [execute,skip,br,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    Branch.taken,guardState,CPU.advance]
  all_goals simp [show s.reg 0#5 = 0#64 from rfl,h]

def advance (dst : Bool) (s : CPU) : CPU :=
  let src := source dst
  let b := s.mem.read8 (s.reg src)
  let t := (s.put 5 (b.zeroExtend 64)).write (s.mem.write8 (s.reg 6) b)
  let t := ((t.put src (s.reg src+1)).put 6 (s.reg 6+1)).put 28 (s.reg 28-1)
  {t with pc := s.pc + if s.reg 28#5 = 1#64 then 18 else 0}

theorem cycle_step (dst : Bool) (s : CPU) : execute (cycle dst) s = advance dst s := by
  have sub (v : Addr) : v + 18446744073709551615#64 = v - 1 := by bv_omega
  have last : s.reg 28#5 - 1#64 = 0#64 ↔ s.reg 28#5 = 1#64 := by bv_omega
  cases dst <;> by_cases h : s.reg 28#5 = 1#64
  all_goals
    simp (config := {decide := true}) [execute,cycle,lbu,sb,add,br,ins,lift,Op.step,
      Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
      Branch.taken,Width.load,Width.store,sub,advance,source,BitVec.add_assoc]
  all_goals simp [CPU.advance,CPU.write,CPU.put,BitVec.add_assoc,last,h]

structure Effect (dst : Bool) (s out : CPU) : Prop where
  src : out.reg (source dst) = s.reg (source dst) + 1
  dest : out.reg 6 = s.reg 6 + 1
  count : out.reg 28 = s.reg 28 - 1
  other : ∀ r : Reg, r ≠ 5 → r ≠ 6 → r ≠ source dst → r ≠ 28 → out.reg r = s.reg r
  pc : out.pc = s.pc + if s.reg 28#5 = 1#64 then 18 else 0
  memory : out.mem = s.mem.write8 (s.reg 6) (s.mem.read8 (s.reg (source dst)))

@[local simp] private theorem pc_reg (s : CPU) (p : Addr) (r : Reg) :
    ({s with pc := p} : CPU).reg r = s.reg r := rfl

theorem cycle_effect (dst : Bool) (s : CPU) : Effect dst s (advance dst s) := by
  cases dst <;> refine ⟨?_,?_,?_,?_,rfl,rfl⟩
  all_goals try solve | simp (config := {decide := true}) only [advance,source,pc_reg,reg_put,reg_write,if_false,if_true]
  all_goals
    intro r a b d e
    simp only [advance,pc_reg,reg_put,reg_write,a,b,d,e,if_false]
    by_cases h : r = 0#5
    · subst r; rfl
    · simp [h]

def byteEvents (pc src dest : Addr) : Events :=
  [[.fetch pc 4,.read src .byte],[.fetch (pc+4) 4,.write dest .byte],
    [.fetch (pc+8) 2],[.fetch (pc+10) 2],[.fetch (pc+12) 2],[.fetch (pc+14) 4]]

theorem byte_events (dst : Bool) (s : CPU) :
    observations (cycle dst) s = byteEvents s.pc (s.reg (source dst)) (s.reg 6) := by
  cases dst <;>
    simp (config := {decide := true}) [observations,cycle,byteEvents,source,lbu,sb,add,br,ins,lift,
      Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
      Crypto.RISCV64.Op.accesses,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,BitVec.add_assoc]

#print axioms guard_step
#print axioms cycle_step
#print axioms cycle_effect
#print axioms byte_events

end Crypto.BlsXmd.RISCV64
