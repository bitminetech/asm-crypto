import Proofs.KzgBlobToKzgCommitment.RISCVBridge
import Proofs.KzgBlobToKzgCommitment.RISCVLincombPath
import Proofs.KzgBlobToKzgCommitment.RISCVForward
import Proofs.KzgBlobToKzgCommitment.RISCVTransfer

import Proofs.KzgBlobToKzgCommitment.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.BlobToKzgCommitment.RISCV64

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

structure ToLincomb (c : Invocation rom base s size) (env : Environment rom base s size) (tick : Nat)
    (m : Machine) (u : CPU) (last : Machine) (v : CPU) : Prop where
  run : Step env tick m u (lincombTrace base (buffers s size).length.base (buffers s size).arena.base) last v
  call : AtCall c v
  args : LincombArgs base s v size
  intact : Intact c v
  kept : Preserved c (annotated s u size) v
  anchor : Anchor s v
  link : v.reg 1#5 = base + 124#64
  dest : v.reg 20#5 = (buffers s size).dest
  point : v.reg 22#5 = (buffers s size).point.base

theorem launch_lincomb (env : Environment rom base s size) (tick : Nat)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m u)
    (idle : Idle c u) (fit : required ≤ size) (r : Resume s s u) (pc : u.pc = base + 70#64)
    (points : u.reg 9#5 = (buffers s size).settings)
    (poly : u.reg 21#5 = (buffers s size).poly.base)
    (output : u.reg 20#5 = (buffers s size).dest)
    : ∃ last v, ToLincomb c env tick m u last v := by
  let raw := runCode (prepareLincomb ++ [lincombCall]) u
  have ready := (c.parent fit).ready
  obtain ⟨args,sp,mem,ret,dest,point⟩ :=
    send_lincomb (n := size) pc r.stack points poly output
  rw [header_eq u poly] at mem
  obtain ⟨path,rights⟩ := lincomb_path idle pc ready poly
  obtain ⟨last,v,run,same,_⟩ := move c env tick board view idle.toIntact.code path rights
  have regs (i : Reg) : v.reg i = raw.reg i := by unfold CPU.reg; rw [← same.registers]
  have site : v.pc = raw.pc := same.pc.symm
  have anchor : Anchor s v := by
    have write_reg (z : CPU) (m : Arm64.Memory) (i : Reg) : (z.write m).reg i = z.reg i := rfl
    refine ⟨(regs _).trans ?_,(regs _).trans ?_⟩
    all_goals
      unfold raw
      rw [run_append,prepare_lincomb_effect]
      change (lincombCall.step (lincombReady u)).reg _ = _
      rw [lincombCall,near_call_reg]
      simp (config := {decide := true}) [reg_put,reg_advance,lincombReady,write_reg,r.gp,r.tp]
  have eq (p : Address) (hit : (scope rom base s size).protected p) :
      v.mem.cells p = (annotated s u size).mem.cells p := (same.memory p hit).symm.trans (congrArg (·.cells p) mem)
  have after := (idle.annotate ready).transport eq
  have placed : LincombArgs base s v size := by
    refine ⟨site.trans args.pc,?_⟩
    rw [← args.request]
    simp only [G1Lincomb.RISCV64.request,regs,raw]
  have lnk : v.reg 1#5 = base + 124#64 := (regs _).trans ret
  have aligned : (v.reg 1#5).toNat % 2 = 0 := by
    rw [lnk]
    exact c.aligned 124 (by decide)
  exact ⟨last,v,run,after.enter fit ((regs _).trans sp) aligned,placed,
    after.toIntact,Preserved.of_cells c eq,anchor,lnk,(regs _).trans dest,(regs _).trans point⟩

#print axioms launch_lincomb
end Crypto.Kzg.BlobToKzgCommitment.RISCV64
