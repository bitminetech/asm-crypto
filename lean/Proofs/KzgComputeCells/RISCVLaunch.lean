import Proofs.KzgComputeCells.RISCVBridge
import Proofs.KzgComputeCells.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCells.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.RISCV64.SailPort
open Crypto.RISCV64 (Reg reg_put reg_advance)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (runCode run_append near_call_reg)

variable {base : Addr} {s u v : CPU} {size : Nat}
    {c : Invocation base s size}

structure ToParse (c : Invocation base s size) (env : Environment base s size) (tick : Nat)
    (m : Machine) (u : CPU) (last : Machine) (v : CPU) : Prop where
  run : Step env tick m u (parseTrace base) last v
  call : AtCall c v
  args : ParseArgs base s v size
  intact : Intact c v
  kept : Preserved c u v
  anchor : Anchor s v
  link : v.reg 1#5 = base + 66#64
  dest : v.reg 19#5 = (buffers s size).output.base
  poly : v.reg 20#5 = (buffers s size).poly.base

theorem launch_parse (env : Environment base s size) (tick : Nat)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m u)
    (idle : Idle c u) (fit : required ≤ size) (r : Resume s s u) (pc : u.pc = base + 46#64)
    (r0 : u.reg 9#5 = (buffers s size).input.base)
    (r1 : u.reg 18#5 = (buffers s size).scratch.base)
    (r2 : u.reg 19#5 = (buffers s size).output.base)
    : ∃ last v, ToParse c env tick m u last v := by
  let raw := runCode (prepareParse ++ [parseCall]) u
  obtain ⟨args,mem,ret,dest,poly⟩ :=
    send_parse (n := size) pc r.stack r0 r1 r2
  obtain ⟨path,rights⟩ := parse_path idle.toIntact pc
  obtain ⟨last,v,run,same,_⟩ := move c env tick board view idle.toIntact.code path rights
  have regs (i : Reg) : v.reg i = raw.reg i := by unfold CPU.reg; rw [← same.registers]
  have site : v.pc = raw.pc := same.pc.symm
  have anchor : Anchor s v := by
    refine ⟨(regs _).trans ?_,(regs _).trans ?_⟩
    all_goals
      unfold raw
      rw [run_append,prepare_parse_effect base u pc]
      change (parseCall.step (parseReady base u)).reg _ = _
      rw [parseCall,near_call_reg]
      simp (config := {decide := true}) [reg_put,reg_advance,parseReady,r.gp,r.tp]
  have eq (p : Address) (hit : (scope base s size).protected p) :
      v.mem.cells p = u.mem.cells p := (same.memory p hit).symm.trans (congrArg (·.cells p) mem)
  have after := idle.transport eq
  have placed : ParseArgs base s v size :=
    ⟨site.trans args.pc,(regs _).trans args.stack,
      (regs _).trans args.input,(regs _).trans args.count,(regs _).trans args.poly⟩
  have lnk : v.reg 1#5 = base + 66#64 := (regs _).trans ret
  have aligned : (v.reg 1#5).toNat % 2 = 0 := by
    rw [lnk]
    exact c.aligned 66 (by decide)
  exact ⟨last,v,run,after.enter fit placed.stack aligned,placed,
    after.toIntact,Preserved.of_cells c eq,anchor,lnk,(regs _).trans dest,(regs _).trans poly⟩

#print axioms launch_parse

structure ToCoeff (c : Invocation base s size) (env : Environment base s size) (tick : Nat)
    (m : Machine) (u : CPU) (last : Machine) (v : CPU) : Prop where
  run : Step env tick m u (coeffTrace base) last v
  call : AtCall c v
  args : CoeffArgs base s v size
  intact : Intact c v
  kept : Preserved c u v
  anchor : Anchor s v
  link : v.reg 1#5 = base + 84#64
  dest : v.reg 19#5 = (buffers s size).output.base
  poly : v.reg 20#5 = (buffers s size).poly.base
  roots : v.reg 21#5 = (buffers s size).inverseRoots.base

theorem launch_coeff (env : Environment base s size) (tick : Nat)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m u)
    (idle : Idle c u) (fit : required ≤ size) (r : Resume s s u) (pc : u.pc = base + 68#64)
    (r2 : u.reg 19#5 = (buffers s size).output.base)
    (r3 : u.reg 20#5 = (buffers s size).poly.base)
    : ∃ last v, ToCoeff c env tick m u last v := by
  let raw := runCode (prepareCoeff ++ [coeffCall]) u
  obtain ⟨args,mem,ret,dest,poly,roots⟩ :=
    send_coeff (n := size) pc r.stack r2 r3
  obtain ⟨path,rights⟩ := coeff_path idle.toIntact pc
  obtain ⟨last,v,run,same,_⟩ := move c env tick board view idle.toIntact.code path rights
  have regs (i : Reg) : v.reg i = raw.reg i := by unfold CPU.reg; rw [← same.registers]
  have site : v.pc = raw.pc := same.pc.symm
  have anchor : Anchor s v := by
    refine ⟨(regs _).trans ?_,(regs _).trans ?_⟩
    all_goals
      unfold raw
      rw [run_append,prepare_coeff_effect u]
      change (coeffCall.step (coeffReady u)).reg _ = _
      rw [coeffCall,near_call_reg]
      simp (config := {decide := true}) [reg_put,reg_advance,coeffReady,r.gp,r.tp]
  have eq (p : Address) (hit : (scope base s size).protected p) :
      v.mem.cells p = u.mem.cells p := (same.memory p hit).symm.trans (congrArg (·.cells p) mem)
  have after := idle.transport eq
  have placed : CoeffArgs base s v size :=
    ⟨site.trans args.pc,(regs _).trans args.stack,
      (regs _).trans args.poly,(regs _).trans args.inverseRoots⟩
  have lnk : v.reg 1#5 = base + 84#64 := (regs _).trans ret
  have aligned : (v.reg 1#5).toNat % 2 = 0 := by
    rw [lnk]
    exact c.aligned 84 (by decide)
  exact ⟨last,v,run,after.enter fit placed.stack aligned,placed,
    after.toIntact,Preserved.of_cells c eq,anchor,lnk,(regs _).trans dest,(regs _).trans poly,(regs _).trans roots⟩

#print axioms launch_coeff

structure ToExtend (c : Invocation base s size) (env : Environment base s size) (tick : Nat)
    (m : Machine) (u : CPU) (last : Machine) (v : CPU) : Prop where
  run : Step env tick m u (extendTrace base) last v
  call : AtCall c v
  args : ExtendArgs base s v size
  intact : Intact c v
  kept : Preserved c u v
  anchor : Anchor s v
  link : v.reg 1#5 = base + 100#64

theorem launch_extend (env : Environment base s size) (tick : Nat)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m u)
    (idle : Idle c u) (fit : required ≤ size) (r : Resume s s u) (pc : u.pc = base + 84#64)
    (r2 : u.reg 19#5 = (buffers s size).output.base)
    (r3 : u.reg 20#5 = (buffers s size).poly.base)
    (r4 : u.reg 21#5 = (buffers s size).inverseRoots.base)
    : ∃ last v, ToExtend c env tick m u last v := by
  let raw := runCode (prepareExtend ++ [extendCall]) u
  obtain ⟨args,mem,ret⟩ :=
    send_extend (n := size) pc r.stack r2 r3 r4
  obtain ⟨path,rights⟩ := extend_path idle.toIntact pc
  obtain ⟨last,v,run,same,_⟩ := move c env tick board view idle.toIntact.code path rights
  have regs (i : Reg) : v.reg i = raw.reg i := by unfold CPU.reg; rw [← same.registers]
  have site : v.pc = raw.pc := same.pc.symm
  have anchor : Anchor s v := by
    refine ⟨(regs _).trans ?_,(regs _).trans ?_⟩
    all_goals
      unfold raw
      rw [run_append,prepare_extend_effect u]
      change (extendCall.step (extendReady u)).reg _ = _
      rw [extendCall,near_call_reg]
      simp (config := {decide := true}) [reg_put,reg_advance,extendReady,r.gp,r.tp]
  have eq (p : Address) (hit : (scope base s size).protected p) :
      v.mem.cells p = u.mem.cells p := (same.memory p hit).symm.trans (congrArg (·.cells p) mem)
  have after := idle.transport eq
  have placed : ExtendArgs base s v size :=
    ⟨site.trans args.pc,(regs _).trans args.stack,
      (regs _).trans args.poly,(regs _).trans args.values,(regs _).trans args.forwardRoots,(regs _).trans args.output⟩
  have lnk : v.reg 1#5 = base + 100#64 := (regs _).trans ret
  have aligned : (v.reg 1#5).toNat % 2 = 0 := by
    rw [lnk]
    exact c.aligned 100 (by decide)
  exact ⟨last,v,run,after.enter fit placed.stack aligned,placed,
    after.toIntact,Preserved.of_cells c eq,anchor,lnk⟩

#print axioms launch_extend

end Crypto.Kzg.ComputeCells.RISCV64
