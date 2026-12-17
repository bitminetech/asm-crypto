import Proofs.KzgComputeBlobKzgProof.RISCVBridge
import Proofs.KzgComputeBlobKzgProof.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.RISCV64

variable {rom : Crypto.Baseline.Region → Prop}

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
  link : v.reg 1#5 = base + 90#64
  setup : v.reg 9#5 = (buffers s size).settings
  dest : v.reg 21#5 = (buffers s size).output.base
  poly : v.reg 22#5 = (buffers s size).poly.base
  z : v.reg 19#5 = (buffers s size).z
  scalar : v.reg 23#5 = (buffers s size).scalar.base
  inputPtr : v.reg 18#5 = (buffers s size).input.base

theorem launch_parse (env : Environment rom base s size) (tick : Nat)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m u)
    (idle : Idle c u) (fit : required ≤ size) (r : Resume s s u) (pc : u.pc = base + 74#64)
    (points : u.reg 9#5 = (buffers s size).settings)
    (r0 : u.reg 18#5 = (buffers s size).input.base)
    (r1 : u.reg 22#5 = (buffers s size).poly.base)
    (r2 : u.reg 21#5 = (buffers s size).output.base)
    (z : u.reg 19#5 = (buffers s size).z)
    (scalarPtr : u.reg 23#5 = (buffers s size).scalar.base)
    (inputPtr : u.reg 18#5 = (buffers s size).input.base)
    : ∃ last v, ToParse c env tick m u last v := by
  let raw := runCode (prepareParse ++ [parseCall]) u
  obtain ⟨args,mem,ret,dest,poly,zz,yy,setup⟩ :=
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
  have scalar : raw.reg 23#5 = u.reg 23#5 := by
    unfold raw
    rw [run_append,prepare_parse_effect base u pc]
    change (parseCall.step (parseReady base u)).reg _ = _
    rw [parseCall,near_call_reg]
    simp (config := {decide := true}) [reg_put,reg_advance,parseReady]
  have eq (p : Address) (hit : (scope rom base s size).protected p) :
      v.mem.cells p = u.mem.cells p := (same.memory p hit).symm.trans (congrArg (·.cells p) mem)
  have after := idle.transport eq
  have placed : ParseArgs base s v size :=
    ⟨site.trans args.pc,(regs _).trans args.stack,
      (regs _).trans args.input,(regs _).trans args.count,(regs _).trans args.poly⟩
  have lnk : v.reg 1#5 = base + 90#64 := (regs _).trans ret
  have aligned : (v.reg 1#5).toNat % 2 = 0 := by
    rw [lnk]
    exact c.aligned 90 (by decide)
  exact ⟨last,v,run,after.enter fit placed.stack aligned,placed,
    after.toIntact,Preserved.of_cells c eq,anchor,lnk,(regs _).trans (setup.trans points),(regs _).trans dest,(regs _).trans poly,
    (regs _).trans (zz.trans z),(regs _).trans (scalar.trans scalarPtr),(regs _).trans (yy.trans inputPtr)⟩

#print axioms launch_parse


end Crypto.Kzg.ComputeBlobKzgProof.RISCV64
