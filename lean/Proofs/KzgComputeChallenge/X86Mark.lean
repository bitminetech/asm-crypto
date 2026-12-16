import Proofs.KzgComputeChallenge.X86Finish
import Proofs.KzgComputeChallenge.Ownership
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeChallenge.X86_64

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Crypto.Baseline.Region → Prop}

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.Linked (LinkedReplay)
def tiny : List Instr := [⟨.mov .d (.reg .rax) (.imm 1),5⟩]
theorem tiny_checked (profile : Profile) : checkFragment profile 164 tiny = true := by
  cases profile <;> decide +kernel
def tinyTrace (base : Val) : Trace := [(base + 164#64,⟨.mov .d (.reg .rax) (.imm 1),5⟩,[])]
def reject : List Instr := [⟨.mov .d (.reg .rax) (.imm 13),5⟩]
theorem reject_checked (profile : Profile) : checkFragment profile 184 reject = true := by
  cases profile <;> decide +kernel
def rejectTrace (base : Val) : Trace := [(base + 184#64,⟨.mov .d (.reg .rax) (.imm 13),5⟩,[])]
def successTrace (base : Val) : Trace := [(base + 144#64,⟨.mov .d (.reg .rax) (.imm 0),5⟩,[])]

variable {profile : Profile} {base : Val} {s u v : Cpu} {size : Nat}
    {c : Invocation rom profile base s size}

structure Marked (c : Invocation rom profile base s size) (env : Environment c) (tick : Nat)
    (u : Cpu) (es : Trace) (off : Nat) (status : Val)
    (v : Cpu) : Prop where
  run : Step (c := c) env tick u es v
  intact : Intact c v
  kept : Preserved c u v
  resume : Resume s s v
  pc : v.rip = base + BitVec.ofNat 64 off
  result : v.regs.get .rax = status

private theorem constant_status (s : Cpu) (dst : GPR) (value : Val) (len : Nat) (live : s.ms = none) :
    step ⟨.mov .d (.reg dst) (.imm value), len⟩ s =
      {s with regs := s.regs.set dst ((value.setWidth 32).setWidth 64), rip := s.rip + BitVec.ofNat 64 len} := by
  simp [X86.step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.setReg, Cpu.setRip, Value.writeView, Crypto.X86_64.trunc32]

theorem mark_tiny (env : Environment c) (tick : Nat)

    (h : Intact c u) (r : Resume s s u) (pc : u.rip = base + 164#64)

    : ∃ v, Marked c env tick u (tinyTrace base) 169 1 v := by
  have effect : execute tiny u = {u with regs := u.regs.set .rax 1, rip := u.rip + 5#64} :=
    constant_status u .rax 1 5 r.live
  have trace : observations tiny u = tinyTrace base := by
    change [(u.rip,(⟨.mov .d (.reg .rax) (.imm 1),5⟩ : Instr),([] : List Crypto.ARM64.Imported.DataAccess))] = _
    rw [pc]
    rfl
  have path : LinkedReplay (family profile base) c.authority u (tinyTrace base) (execute tiny u) := by
    rw [← trace]
    refine fragment_replay (tiny_checked profile) pc h.loaded c.image.rights ?_ (by rw [effect];exact r.live)
    intro e hit a member
    rw [trace,tinyTrace] at hit
    obtain rfl := List.mem_singleton.mp hit
    cases member
  rw [effect] at path
  obtain ⟨m,run,eq⟩ := move c env tick path
  refine ⟨{u with mem := m,regs := u.regs.set .rax 1,rip := u.rip + 5#64},run,h.transport eq,Preserved.of_cells c eq,
    ⟨?_,r.live,run.platform.trans r.platform⟩,?_,?_⟩
  · change (u.regs.set .rax 1).get .rsp = _
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp)]
    exact r.stack
  · change u.rip + 5#64 = _
    rw [pc,BitVec.add_assoc]
    rfl
  · change (u.regs.set .rax 1).get .rax = _
    rw [Regs.get_set_same]

theorem mark_reject (env : Environment c) (tick : Nat)

    (h : Intact c u) (r : Resume s s u) (pc : u.rip = base + 184#64)

    : ∃ v, Marked c env tick u (rejectTrace base) 189 13 v := by
  have effect : execute reject u = {u with regs := u.regs.set .rax 13, rip := u.rip + 5#64} :=
    constant_status u .rax 13 5 r.live
  have trace : observations reject u = rejectTrace base := by
    change [(u.rip,(⟨.mov .d (.reg .rax) (.imm 13),5⟩ : Instr),([] : List Crypto.ARM64.Imported.DataAccess))] = _
    rw [pc]
    rfl
  have path : LinkedReplay (family profile base) c.authority u (rejectTrace base) (execute reject u) := by
    rw [← trace]
    refine fragment_replay (reject_checked profile) pc h.loaded c.image.rights ?_ (by rw [effect];exact r.live)
    intro e hit a member
    rw [trace,rejectTrace] at hit
    obtain rfl := List.mem_singleton.mp hit
    cases member
  rw [effect] at path
  obtain ⟨m,run,eq⟩ := move c env tick path
  refine ⟨{u with mem := m,regs := u.regs.set .rax 13,rip := u.rip + 5#64},run,h.transport eq,Preserved.of_cells c eq,
    ⟨?_,r.live,run.platform.trans r.platform⟩,?_,?_⟩
  · change (u.regs.set .rax 13).get .rsp = _
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp)]
    exact r.stack
  · change u.rip + 5#64 = _
    rw [pc,BitVec.add_assoc]
    rfl
  · change (u.regs.set .rax 13).get .rax = _
    rw [Regs.get_set_same]

theorem mark_success (env : Environment c) (tick : Nat)

    (h : Intact c u) (r : Resume s s u) (pc : u.rip = base + 144#64)

    : ∃ v, Marked c env tick u (successTrace base) 149 0 v := by
  have effect : execute success u = {u with regs := u.regs.set .rax 0, rip := u.rip + 5#64} :=
    constant_status u .rax 0 5 r.live
  have trace : observations success u = successTrace base := by
    change [(u.rip,(⟨.mov .d (.reg .rax) (.imm 0),5⟩ : Instr),([] : List Crypto.ARM64.Imported.DataAccess))] = _
    rw [pc]
    rfl
  have path : LinkedReplay (family profile base) c.authority u (successTrace base) (execute success u) := by
    rw [← trace]
    refine fragment_replay (success_checked profile) pc h.loaded c.image.rights ?_ (by rw [effect];exact r.live)
    intro e hit a member
    rw [trace,successTrace] at hit
    obtain rfl := List.mem_singleton.mp hit
    cases member
  rw [effect] at path
  obtain ⟨m,run,eq⟩ := move c env tick path
  refine ⟨{u with mem := m,regs := u.regs.set .rax 0,rip := u.rip + 5#64},run,h.transport eq,Preserved.of_cells c eq,
    ⟨?_,r.live,run.platform.trans r.platform⟩,?_,?_⟩
  · change (u.regs.set .rax 0).get .rsp = _
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp)]
    exact r.stack
  · change u.rip + 5#64 = _
    rw [pc,BitVec.add_assoc]
    rfl
  · change (u.regs.set .rax 0).get .rax = _
    rw [Regs.get_set_same]

#print axioms mark_reject
#print axioms mark_tiny
#print axioms mark_success

end Crypto.Kzg.ComputeChallenge.X86_64
