import Proofs.BlsXmd.RISCVProgram
import Proofs.BlsXmd.ARMBytes
import Proofs.Poly1305.RISCV64TraceFlow
import Proofs.Poly1305.RISCV64BlocksGrants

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

abbrev Events := List (List Access)

variable {bytes : List (Array UInt8)} {base : Addr} {s t u : CPU} {ops : List Op}
  {events trace : Events} {off i n : Nat} {dst : Bool}

structure Ready (bytes : List (Array UInt8)) (base : Addr) (s : CPU) : Prop where
  code : loaded bytes base s
  grants : CodeGrants bytes base s

def Local (bytes : List (Array UInt8)) (base : Addr) (s : CPU) (events : Events) (t : CPU) :=
  ∃ ops, Replay bytes base s ops events t

theorem Local.append (h : Local bytes base s events t) (g : Local bytes base t trace u) :
    Local bytes base s (events ++ trace) u := by
  obtain ⟨_,l⟩ := h
  obtain ⟨_,r⟩ := g
  exact ⟨_,l.append r⟩

theorem Ready.keep (h : Ready bytes base s) (path : Local bytes base s events t) :
    Ready bytes base t := by
  obtain ⟨_,run⟩ := path
  obtain ⟨code,grants⟩ := run.keeps_code h.code h.grants
  exact ⟨code,grants⟩

def accesses (events : Events) := events.flatMap (·.drop 1)

theorem observed (ops : List Op) (s : CPU) :
    accesses (observations ops s) = dataEvents ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons o rest ih =>
    rw [observations,accesses,List.flatMap_cons,dataEvents,← ih];rfl

def Permitted (s : CPU) (events : Events) :=
  ∀ a ∈ accesses events, a.permitted s.mem = true

theorem fragment (check : checkFragment bytes off ops = true)
    (pc : s.pc = addr base off) (h : Ready bytes base s)
    (step : execute ops s = t) (obs : observations ops s = events) (ok : Permitted s events) :
    Local bytes base s events t := by
  have permit := data_grants_of_events ops s (by rw [← observed,obs];exact ok)
  obtain ⟨tr,replay⟩ := fragment_replay check pc h.code h.grants permit
  rw [replay.observations_eq,obs,step] at replay
  exact ⟨_,replay⟩

#print axioms Local.append
#print axioms Ready.keep
#print axioms observed
#print axioms fragment

end Crypto.BlsXmd.RISCV64
