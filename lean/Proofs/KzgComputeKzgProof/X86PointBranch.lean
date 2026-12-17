import Proofs.KzgComputeKzgProof.X86Branch
import Proofs.KzgComputeKzgProof.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeKzgProof.X86_64

variable {rom : Crypto.Baseline.Region → Prop}

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open X86
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append move move_effect)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted)
open Crypto.Kzg.FrPow.X86_64 (region_data)
variable {profile : Profile} {base : Val} {s u : Cpu} {size : Nat} {c : Invocation rom profile base s size}

def pointChecked (s : Cpu) := step decodeBranch (step testDecode s)

theorem point_return (site : u.rip = base + 100#64)
    (live : u.ms = none) (target : canonical (base + 179#64) = true)
    (possible : u.regs.get .rax = 0 ∨ u.regs.get .rax = 10)
    : (pointChecked u).rip = base + (if u.regs.get .rax = 0 then 105#64 else 179#64) ∧
      (pointChecked u).mem = u.mem ∧ (pointChecked u).regs = u.regs ∧ (pointChecked u).ms = none := by
  have dest : canonical (u.rip + 79#64) = true := by rw [site,BitVec.add_assoc];exact target
  obtain ⟨eq,regs,mem,ok⟩ := decode_effect u live dest possible
  refine ⟨?_,mem,regs,ok⟩
  rw [pointChecked,eq,site,BitVec.add_assoc]
  split <;> rfl

def pointTrace (base : Val) : Trace := [(base + 100#64,testDecode,[]),(base + 103#64,decodeBranch,[])]

theorem point_trace (pc : u.rip = base + 100#64) (live : u.ms = none) :
    observations [testDecode,decodeBranch] u = pointTrace base := by
  have tested : step testDecode u =
      (u.undefBit.2.setFlags (Flags.logic .q (Value.trunc .q (u.regs.get .rax)) u.undefBit.1 u.flags)).setRip
        (u.rip + 3#64) := by
    simp [testDecode,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.getReg]
    all_goals rfl
  change [(u.rip,testDecode,([] : List DataAccess)),((step testDecode u).rip,decodeBranch,[])] = _
  rw [tested]
  simp only [Cpu.setRip,pc,BitVec.add_assoc]
  rfl

theorem point_path (h : Intact c u) (pc : u.rip = base + 100#64) (live : u.ms = none)
    (endLive : (pointChecked u).ms = none) :
    LinkedReplay (family profile base) c.authority u (pointTrace base) (pointChecked u) := by
  rw [← point_trace pc live]
  refine fragment_replay (decoded_checked profile) pc h.loaded c.image.rights ?_ endLive
  intro e seen a member
  rw [point_trace pc live,pointTrace] at seen
  simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with rfl | rfl <;> cases member

structure PointTested (c : Invocation rom profile base s size) (env : Environment c) (tick : Nat)
    (u : Cpu) (v : Cpu) : Prop where
  run : Step (c := c) env tick u (pointTrace base) v
  idle : Idle c v
  kept : Preserved c u v
  resume : Resume s s v
  pc : v.rip = base + (if u.regs.get .rax = 0 then 105#64 else 179#64)
  status : v.regs.get .rax = u.regs.get .rax
  setup : v.regs.get .rbx = u.regs.get .rbx
  dest : v.regs.get .r14 = u.regs.get .r14
  poly : v.regs.get .r13 = u.regs.get .r13
  z : v.regs.get .r12 = u.regs.get .r12
  y : v.regs.get .r15 = u.regs.get .r15

theorem test_point (env : Environment c) (tick : Nat)

    (idle : Idle c u) (r : Resume s s u) (pc : u.rip = base + 100#64)
    (possible : u.regs.get .rax = 0 ∨ u.regs.get .rax = 10)
    : ∃ v, PointTested c env tick u v := by

  obtain ⟨site,mem,regs,live⟩ := point_return pc r.live (c.target 179 (by cases profile <;> decide +kernel)) possible
  have path := point_path idle.toIntact pc r.live live
  obtain ⟨m,run,eq⟩ := move c env tick path
  let v := {pointChecked u with mem := m}
  rw [mem] at eq
  have same (i : X86.GPR) : v.regs.get i = u.regs.get i := congrArg (·.get i) regs
  exact ⟨v,run,idle.transport eq,Preserved.of_cells c eq,
    ⟨(same _).trans r.stack,live,run.platform.trans r.platform⟩,site,same _,same _,same _,same _,same _,same _⟩

#print axioms test_point

end Crypto.Kzg.ComputeKzgProof.X86_64
