import Proofs.KzgComputeCellsAndKzgProofs.RISCVBridge
import Proofs.KzgComputeCellsAndKzgProofs.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.RISCV64

variable {rom : Crypto.Baseline.Region → Prop}
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.RISCV64.SailPort
open Crypto.RISCV64 (Reg reg_put reg_advance)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (runCode run_append near_call_reg)

variable {base : Addr} {s u v : CPU} {size : Nat}
    {c : Invocation rom base s size}

structure ToParse (c : Invocation rom base s size) (env : Environment rom base s size) (tick : Nat)
    (m : Machine) (u : CPU) (last : Machine) (v : CPU) : Prop where
  run : Step env tick m u (parseTrace base) last v
  call : AtCall c v
  args : ParseArgs base s v size
  intact : Intact c v
  kept : Preserved c u v
  anchor : Anchor s v
  link : v.reg 1#5 = base + 70#64
  setup : v.reg 9#5 = (buffers s size).setup.base
  dest : v.reg 20#5 = (buffers s size).output.base
  proofs : v.reg 21#5 = (buffers s size).out.base
  poly : v.reg 22#5 = (buffers s size).poly.base

theorem launch_parse (env : Environment rom base s size) (tick : Nat)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m u)
    (idle : Idle c u) (fit : required ≤ size) (r : Resume s s u) (pc : u.pc = base + 50#64)
    (r0 : u.reg 9#5 = (buffers s size).setup.base)
    (r1 : u.reg 18#5 = (buffers s size).input.base)
    (r2 : u.reg 19#5 = (buffers s size).scratch.base)
    (r3 : u.reg 20#5 = (buffers s size).output.base)
    (r4 : u.reg 21#5 = (buffers s size).out.base)
    : ∃ last v, ToParse c env tick m u last v := by
  let raw := runCode (prepareParse ++ [parseCall]) u
  obtain ⟨args,mem,ret,setup,dest,proofs,poly⟩ :=
    send_parse (n := size) pc r.stack r0 r1 r2 r3 r4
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
  have eq (p : Address) (hit : (scope rom base s size).protected p) :
      v.mem.cells p = u.mem.cells p := (same.memory p hit).symm.trans (congrArg (·.cells p) mem)
  have after := idle.transport eq
  have placed : ParseArgs base s v size :=
    ⟨site.trans args.pc,(regs _).trans args.stack,
      (regs _).trans args.input,(regs _).trans args.count,(regs _).trans args.poly⟩
  have lnk : v.reg 1#5 = base + 70#64 := (regs _).trans ret
  have aligned : (v.reg 1#5).toNat % 2 = 0 := by
    rw [lnk]
    exact c.aligned 70 (by decide)
  exact ⟨last,v,run,after.enter fit placed.stack aligned,placed,
    after.toIntact,Preserved.of_cells c eq,anchor,lnk, (regs _).trans setup,(regs _).trans dest,(regs _).trans proofs,(regs _).trans poly⟩

#print axioms launch_parse

structure ToCoeff (c : Invocation rom base s size) (env : Environment rom base s size) (tick : Nat)
    (m : Machine) (u : CPU) (last : Machine) (v : CPU) : Prop where
  run : Step env tick m u (coeffTrace base) last v
  call : AtCall c v
  args : CoeffArgs base s v size
  intact : Intact c v
  kept : Preserved c u v
  anchor : Anchor s v
  link : v.reg 1#5 = base + 86#64
  setup : v.reg 9#5 = (buffers s size).setup.base
  dest : v.reg 20#5 = (buffers s size).output.base
  proofs : v.reg 21#5 = (buffers s size).out.base
  poly : v.reg 22#5 = (buffers s size).poly.base

theorem launch_coeff (env : Environment rom base s size) (tick : Nat)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m u)
    (idle : Idle c u) (fit : required ≤ size) (r : Resume s s u) (pc : u.pc = base + 72#64)
    (r0 : u.reg 9#5 = (buffers s size).setup.base)
    (r3 : u.reg 20#5 = (buffers s size).output.base)
    (r4 : u.reg 21#5 = (buffers s size).out.base)
    (r5 : u.reg 22#5 = (buffers s size).poly.base)
    : ∃ last v, ToCoeff c env tick m u last v := by
  let raw := runCode (prepareCoeff ++ [coeffCall]) u
  obtain ⟨args,mem,ret,setup,dest,proofs,poly⟩ :=
    send_coeff (n := size) pc r.stack r0 r3 r4 r5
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
  have eq (p : Address) (hit : (scope rom base s size).protected p) :
      v.mem.cells p = u.mem.cells p := (same.memory p hit).symm.trans (congrArg (·.cells p) mem)
  have after := idle.transport eq
  have placed : CoeffArgs base s v size :=
    ⟨site.trans args.pc,(regs _).trans args.stack,
      (regs _).trans args.poly,(regs _).trans args.inverseRoots⟩
  have lnk : v.reg 1#5 = base + 86#64 := (regs _).trans ret
  have aligned : (v.reg 1#5).toNat % 2 = 0 := by
    rw [lnk]
    exact c.aligned 86 (by decide)
  exact ⟨last,v,run,after.enter fit placed.stack aligned,placed,
    after.toIntact,Preserved.of_cells c eq,anchor,lnk, (regs _).trans setup,(regs _).trans dest,(regs _).trans proofs,(regs _).trans poly⟩

#print axioms launch_coeff

structure ToFk20 (c : Invocation rom base s size) (env : Environment rom base s size) (tick : Nat)
    (m : Machine) (u : CPU) (last : Machine) (v : CPU) : Prop where
  run : Step env tick m u (fk20Trace base) last v
  call : AtCall c v
  args : Fk20Args base s v size
  intact : Intact c v
  kept : Preserved c u v
  anchor : Anchor s v
  link : v.reg 1#5 = base + 106#64

theorem launch_fk20 (env : Environment rom base s size) (tick : Nat)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m u)
    (idle : Idle c u) (fit : required ≤ size) (r : Resume s s u) (pc : u.pc = base + 86#64)
    (r0 : u.reg 9#5 = (buffers s size).setup.base)
    (r3 : u.reg 20#5 = (buffers s size).output.base)
    (r4 : u.reg 21#5 = (buffers s size).out.base)
    (r5 : u.reg 22#5 = (buffers s size).poly.base)
    : ∃ last v, ToFk20 c env tick m u last v := by
  let raw := runCode (prepareFk20 ++ [fk20Call]) u
  obtain ⟨args,mem,ret⟩ :=
    send_fk20 (n := size) pc r.stack r0 r3 r4 r5
  obtain ⟨path,rights⟩ := fk20_path idle.toIntact pc
  obtain ⟨last,v,run,same,_⟩ := move c env tick board view idle.toIntact.code path rights
  have regs (i : Reg) : v.reg i = raw.reg i := by unfold CPU.reg; rw [← same.registers]
  have site : v.pc = raw.pc := same.pc.symm
  have anchor : Anchor s v := by
    refine ⟨(regs _).trans ?_,(regs _).trans ?_⟩
    all_goals
      unfold raw
      rw [run_append,prepare_fk20_effect u]
      change (fk20Call.step (fk20Ready u)).reg _ = _
      rw [fk20Call,near_call_reg]
      simp (config := {decide := true}) [reg_put,reg_advance,fk20Ready,r.gp,r.tp]
  have eq (p : Address) (hit : (scope rom base s size).protected p) :
      v.mem.cells p = u.mem.cells p := (same.memory p hit).symm.trans (congrArg (·.cells p) mem)
  have after := idle.transport eq
  have placed : Fk20Args base s v size :=
    ⟨site.trans args.pc,(regs _).trans args.stack,
      (regs _).trans args.setup,(regs _).trans args.poly,(regs _).trans args.arena,(regs _).trans args.output,(regs _).trans args.out⟩
  have lnk : v.reg 1#5 = base + 106#64 := (regs _).trans ret
  have aligned : (v.reg 1#5).toNat % 2 = 0 := by
    rw [lnk]
    exact c.aligned 106 (by decide)
  exact ⟨last,v,run,after.enter fit placed.stack aligned,placed,
    after.toIntact,Preserved.of_cells c eq,anchor,lnk⟩

#print axioms launch_fk20

end Crypto.Kzg.ComputeCellsAndKzgProofs.RISCV64
