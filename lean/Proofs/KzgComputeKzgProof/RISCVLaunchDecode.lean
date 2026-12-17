import Proofs.KzgComputeKzgProof.RISCVBridge
import Proofs.KzgComputeKzgProof.RISCVSendDecode
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeKzgProof.RISCV64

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

structure ToDecode (c : Invocation rom base s size) (env : Environment rom base s size) (tick : Nat)
    (m : Machine) (u : CPU) (last : Machine) (v : CPU) : Prop where
  run : Step env tick m u (decodeTrace base) last v
  call : AtCall c v
  args : DecodeArgs base s v size
  intact : Intact c v
  kept : Preserved c u v
  anchor : Anchor s v
  link : v.reg 1#5 = base + 90#64
  setup : v.reg 9#5 = (buffers s size).settings
  dest : v.reg 21#5 = (buffers s size).dest
  poly : v.reg 23#5 = (buffers s size).poly.base
  y : v.reg 22#5 = (buffers s size).y
  scalar : v.reg 24#5 = (buffers s size).scalar.base

theorem launch_decode (env : Environment rom base s size) (tick : Nat)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m u)
    (idle : Idle c u) (fit : required ≤ size) (r : Resume s s u) (pc : u.pc = base + 74#64)
    (setup : u.reg 9#5 = (buffers s size).settings)
    (dest : u.reg 21#5 = (buffers s size).dest)
    (poly : u.reg 23#5 = (buffers s size).poly.base)
    (z : u.reg 19#5 = (buffers s size).z)
    (y : u.reg 22#5 = (buffers s size).y)
    : ∃ last v, ToDecode c env tick m u last v := by
  let raw := runCode (prepareDecode ++ [decodeCall]) u
  obtain ⟨args,sp,mem,ret,p_setup,p_dest,p_poly,p_y,p_scalar⟩ :=
    send_decode (n := size) pc r.stack setup dest poly z y
  obtain ⟨path,rights⟩ := decode_path idle.toIntact pc
  obtain ⟨last,v,run,same,_⟩ := move c env tick board view idle.toIntact.code path rights
  have regs (i : Reg) : v.reg i = raw.reg i := by unfold CPU.reg; rw [← same.registers]
  have site : v.pc = raw.pc := same.pc.symm
  have anchor : Anchor s v := by
    refine ⟨(regs _).trans ?_,(regs _).trans ?_⟩
    all_goals
      unfold raw
      rw [run_append,prepare_decode_effect]
      change (decodeCall.step (decodeReady u)).reg _ = _
      rw [decodeCall,near_call_reg]
      simp (config := {decide := true}) [reg_put,reg_advance,decodeReady,r.gp,r.tp]
  have eq (p : Address) (hit : (scope rom base s size).protected p) :
      v.mem.cells p = u.mem.cells p := (same.memory p hit).symm.trans (congrArg (·.cells p) mem)
  have after := idle.transport eq
  have placed : DecodeArgs base s v size := by
    exact ⟨site.trans args.pc,(regs _).trans args.input,(regs _).trans args.output⟩
  have lnk : v.reg 1#5 = base + 90#64 := (regs _).trans ret
  have aligned : (v.reg 1#5).toNat % 2 = 0 := by
    rw [lnk]
    exact c.aligned 90 (by decide)
  exact ⟨last,v,run,after.enter fit ((regs _).trans sp) aligned,placed,
    after.toIntact,Preserved.of_cells c eq,anchor,lnk,
    (regs _).trans p_setup,(regs _).trans p_dest,(regs _).trans p_poly,(regs _).trans p_y,(regs _).trans p_scalar⟩

#print axioms launch_decode
end Crypto.Kzg.ComputeKzgProof.RISCV64
