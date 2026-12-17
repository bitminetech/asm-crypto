import Proofs.KzgBlobToKzgCommitment.RISCVBridge
import Proofs.KzgBlobToKzgCommitment.RISCVCompressPath
import Proofs.KzgBlobToKzgCommitment.RISCVLastCall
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

structure ToCompress (c : Invocation rom base s size) (env : Environment rom base s size) (tick : Nat)
    (m : Machine) (u : CPU) (last : Machine) (v : CPU) : Prop where
  run : Step env tick m u (compressTrace base) last v
  call : AtCall c v
  args : CompressArgs base s v size
  intact : Intact c v
  kept : Preserved c u v
  anchor : Anchor s v
  link : v.reg 1#5 = base + 132#64

theorem launch_compress (env : Environment rom base s size) (tick : Nat)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m u)
    (idle : Idle c u) (fit : required ≤ size) (r : Resume s s u) (pc : u.pc = base + 124#64)
    (point : u.reg 22#5 = (buffers s size).point.base)
    (output : u.reg 20#5 = (buffers s size).dest)
    : ∃ last v, ToCompress c env tick m u last v := by
  let raw := runCode (prepareCompress ++ [compressCall]) u
  obtain ⟨args,sp,mem,ret⟩ :=
    send_compress (n := size) pc r.stack point output
  obtain ⟨path,rights⟩ := compress_path idle.toIntact pc
  obtain ⟨last,v,run,same,_⟩ := move c env tick board view idle.toIntact.code path rights
  have regs (i : Reg) : v.reg i = raw.reg i := by unfold CPU.reg; rw [← same.registers]
  have site : v.pc = raw.pc := same.pc.symm
  have anchor : Anchor s v := by
    refine ⟨(regs _).trans ?_,(regs _).trans ?_⟩
    all_goals
      unfold raw
      rw [run_append,prepare_compress_effect]
      change (compressCall.step (compressReady u)).reg _ = _
      rw [compressCall,near_call_reg]
      simp (config := {decide := true}) [reg_put,reg_advance,compressReady,r.gp,r.tp]
  have eq (p : Address) (hit : (scope rom base s size).protected p) :
      v.mem.cells p = u.mem.cells p := (same.memory p hit).symm.trans (congrArg (·.cells p) mem)
  have after := idle.transport eq
  have placed : CompressArgs base s v size := by
    exact ⟨site.trans args.pc,(regs _).trans args.point,(regs _).trans args.output⟩
  have lnk : v.reg 1#5 = base + 132#64 := (regs _).trans ret
  have aligned : (v.reg 1#5).toNat % 2 = 0 := by
    rw [lnk]
    exact c.aligned 132 (by decide)
  exact ⟨last,v,run,after.enter fit ((regs _).trans sp) aligned,placed,
    after.toIntact,Preserved.of_cells c eq,anchor,lnk⟩

#print axioms launch_compress
end Crypto.Kzg.BlobToKzgCommitment.RISCV64
