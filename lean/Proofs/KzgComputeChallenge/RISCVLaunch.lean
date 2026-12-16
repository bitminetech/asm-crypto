import Proofs.KzgComputeChallenge.RISCVBridge
import Proofs.KzgComputeChallenge.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeChallenge.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Crypto.Baseline.Region → Prop}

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
  link : v.reg 1#5 = base + 68#64
  blob : v.reg 9#5 = (buffers s size).input.base
  commitment : v.reg 18#5 = (buffers s size).commit.base
  dest : v.reg 20#5 = (buffers s size).output.base
  poly : v.reg 21#5 = (buffers s size).poly.base

theorem launch_parse (env : Environment rom base s size) (tick : Nat)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m u)
    (idle : Idle c u) (fit : required ≤ size) (r : Resume s s u) (pc : u.pc = base + 48#64)
    (r0 : u.reg 9#5 = (buffers s size).input.base)
    (comm : u.reg 18#5 = (buffers s size).commit.base)
    (r1 : u.reg 19#5 = (buffers s size).scratch.base)
    (r2 : u.reg 20#5 = (buffers s size).output.base)
    : ∃ last v, ToParse c env tick m u last v := by
  let raw := runCode (prepareParse ++ [parseCall]) u
  obtain ⟨args,mem,ret,blob,key,dest,poly⟩ :=
    send_parse (n := size) pc r.stack r0 comm r1 r2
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
  have lnk : v.reg 1#5 = base + 68#64 := (regs _).trans ret
  have aligned : (v.reg 1#5).toNat % 2 = 0 := by
    rw [lnk]
    exact c.aligned 68 (by decide)
  exact ⟨last,v,run,after.enter fit placed.stack aligned,placed,
    after.toIntact,Preserved.of_cells c eq,anchor,lnk,(regs _).trans blob,(regs _).trans key,(regs _).trans dest,(regs _).trans poly⟩

#print axioms launch_parse

end Crypto.Kzg.ComputeChallenge.RISCV64
