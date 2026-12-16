import Proofs.KzgExtendedCells.X86After
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 15000
set_option maxRecDepth 65000

namespace Crypto.Kzg.ExtendedCells.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append move move_effect)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.X86_64 (Event DataByte savedReg ReportedAccess)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.HMACSHA256.X86_64 (rangeEvents)
open Crypto.Kzg.RootsOfUnity.Qualified.X86_64 (nearCall)
open Crypto.Keccak256 (byteLength)


variable {profile : Profile} {base : Val} {s u : Cpu}


set_option maxHeartbeats 2400000
set_option maxRecDepth 30000
open Crypto.Poly1305.X86_64 (step_add_operand)
def initOut (s : Cpu) := {s with regs := s.regs.set .r13 8192, rip := s.rip + 6}
abbrev nextOut := advanced
def initTrace (base : Val) : List Event := [(base+117,⟨.mov .d (.reg .r13) (.imm 8192),6⟩,[])]
def nextTrace (base : Val) : List Event :=
  [(base+134,⟨.bin .add .q (.reg .rbx) (.imm 32),4⟩,[]),
   (base+138,⟨.bin .add .q (.reg .r12) (.imm 32),4⟩,[]),
   (base+142,⟨.bin .sub .q (.reg .r13) (.imm 1),4⟩,[]),(base+146,encodeBranch,[])]

theorem init_trace (pc : u.rip = base + 117#64) :
    observations initEncode u = initTrace base := by
  simp only [observations,initEncode,rangeEvents,pc];rfl

theorem next_trace (pc : u.rip = base + 134#64) (live : u.ms = none) :
    observations (nextEncode ++ [encodeBranch]) u = nextTrace base := by
  simp only [observations,nextEncode,List.cons_append,List.nil_append,rangeEvents]
  rw [step_add_operand _ _ _ _ live rfl,step_add_operand _ _ _ _ (by exact live) rfl,
    step_sub_reg_imm _ _ _ (by exact live)]
  simp (config := {decide := true}) [pc,BitVec.add_assoc,Cpu.setRip,Cpu.setFlags,Cpu.setReg,nextTrace,encodeBranch,
    Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess]
  all_goals rfl

theorem init_path (c : Invocation profile base s) (pc : u.rip = base + 117#64) (live : u.ms = none)
    (fixed : ∀ r ∈ fixedRegions profile base s, ∀ p, r.Contains p → u.mem.read p = s.mem.read p) :
    LinkedReplay (family profile base) c.authority u (initTrace base) (initOut u) := by
  have steps := init_effect u live
  rw [←init_trace pc]
  unfold initOut
  rw [←steps]
  refine fragment_replay (init_checked profile) pc (c.reload (u := u) fixed) c.wrapper_code ?_
    ((congrArg Cpu.ms steps).trans live)
  intro e seen a member
  rw [init_trace pc,initTrace] at seen
  simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with rfl <;> cases member

theorem next_path (c : Invocation profile base s) (pc : u.rip = base + 134#64) (live : u.ms = none)
    (fixed : ∀ r ∈ fixedRegions profile base s, ∀ p, r.Contains p → u.mem.read p = s.mem.read p) :
    LinkedReplay (family profile base) c.authority u (nextTrace base) (nextOut u) := by
  have target : canonical (u.rip - 11) = true := by
    rw [pc,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact (c.parentExecute.code 123 (by cases profile <;> decide +kernel)).1
  have steps := next_effect u live target
  rw [←next_trace pc live]
  unfold nextOut
  rw [←steps]
  refine fragment_replay (next_checked profile) pc (c.reload (u := u) fixed) c.wrapper_code ?_
    ((congrArg Cpu.ms steps).trans live)
  intro e seen a member
  rw [next_trace pc live,nextTrace] at seen
  simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl <;> cases member

end Crypto.Kzg.ExtendedCells.X86_64
