import Proofs.KzgComputeKzgProof.RISCVBranch
import Proofs.KzgComputeKzgProof.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeKzgProof.RISCV64

variable {rom : Crypto.Baseline.Region → Prop}

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.RISCV64 (Access memoryEvent)
open Crypto.RISCV64.Linked (Replay fragment_replay)
open Crypto.X25519.Invert.RISCV64 (observations execute)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (runCode)
variable {base : Addr} {s u : CPU} {size : Nat} {c : Invocation rom base s size}

def pointChecked (s : CPU) := decodeBranch.step s

theorem point_return (site : u.pc = base + 90#64)
    : (pointChecked u).pc = base + (if u.reg 10#5 = 0 then 92#64 else 136#64) ∧
      (pointChecked u).mem = u.mem ∧ (∀ r, (pointChecked u).reg r = u.reg r) := by
  rw [pointChecked,decode_effect]
  split <;> simp only [Crypto.RISCV64.CPU.advance,site,BitVec.add_assoc] <;> exact ⟨rfl,trivial,fun _ => rfl⟩

def pointTrace (base : Addr) : Trace := [[.fetch (base + 90#64) 2]]

theorem point_trace (pc : u.pc = base + 90#64) : observations decodedFragment u = pointTrace base := by
  change [[Access.fetch (u.pc) 2]] = _
  simp only [pc,BitVec.add_assoc]
  rfl

theorem point_path (h : Intact c u) (pc : u.pc = base + 90#64) :
    Replay (images base) u (pointTrace base) (runCode [decodeBranch] u) ∧
    Allowed rom base s size (pointTrace base) := by
  constructor
  · obtain ⟨loaded,rights⟩ := c.reload (u := u) h.code
    have steps : execute decodedFragment u = runCode [decodeBranch] u := by rw [lifted_execute,decoded_lift]
    rw [← point_trace pc,← steps]
    exact fragment_replay (r := ()) (decoded_checked base) pc loaded rights ⟨rfl, trivial⟩
  · intro e mem b hb
    simp only [pointTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl <;> obtain rfl := List.mem_singleton.mp hb
    · exact c.wrapper_fetch 90 2 (by decide +kernel)

open Crypto.RISCV64.SailPort
open Crypto.RISCV64 (Reg)
structure PointTested (c : Invocation rom base s size) (env : Environment rom base s size) (tick : Nat)
    (m : Machine) (u : CPU) (last : Machine) (v : CPU) : Prop where
  run : Step env tick m u (pointTrace base) last v
  idle : Idle c v
  kept : Preserved c u v
  resume : Resume s s v
  pc : v.pc = base + (if u.reg 10#5 = 0 then 92#64 else 136#64)
  status : v.reg 10#5 = u.reg 10#5
  setup : v.reg 9#5 = u.reg 9#5
  dest : v.reg 21#5 = u.reg 21#5
  poly : v.reg 23#5 = u.reg 23#5
  z : v.reg 19#5 = u.reg 19#5
  y : v.reg 22#5 = u.reg 22#5
  scalar : v.reg 24#5 = u.reg 24#5

theorem test_point (env : Environment rom base s size) (tick : Nat)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m u)
    (idle : Idle c u) (r : Resume s s u) (pc : u.pc = base + 90#64)

    : ∃ last v, PointTested c env tick m u last v := by
  obtain ⟨site,mem,regs⟩ := point_return pc
  obtain ⟨path,rights⟩ := point_path idle.toIntact pc
  obtain ⟨last,v,run,agree,_⟩ := move c env tick board view idle.toIntact.code path rights
  have cells : Crypto.ARM64.Imported.SameCellsOn (scope rom base s size).protected (pointChecked u).mem v.mem :=
    agree.memory
  have vpc : v.pc = (pointChecked u).pc := agree.pc.symm
  have same (i : Reg) : v.reg i = u.reg i := by
    apply Eq.trans _ (regs i)
    unfold CPU.reg
    rw [← agree.registers]
    rfl
  have resume : Resume s s v := ⟨(same _).trans r.stack,(same _).trans r.gp,(same _).trans r.tp⟩
  have eq (p : Address) (hit : (scope rom base s size).protected p) :
      v.mem.cells p = u.mem.cells p := (cells p hit).symm.trans (congrArg (·.cells p) mem)
  exact ⟨last,v,run,idle.transport eq,Preserved.of_cells c eq,resume,
    vpc.trans site,same _,same _,same _,same _,same _,same _,same _⟩

#print axioms test_point

end Crypto.Kzg.ComputeKzgProof.RISCV64
