import Proofs.KzgBlobToKzgCommitment.ARMBridge
import Proofs.KzgBlobToKzgCommitment.ARMCompressPath
import Proofs.KzgBlobToKzgCommitment.ARMLastCall
import Proofs.KzgBlobToKzgCommitment.ARMTransfer

import Proofs.KzgBlobToKzgCommitment.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.BlobToKzgCommitment.ARM64

variable {rom : Crypto.Baseline.Region → Prop}

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.ARM64.Imported (runDecoded CPUProjection)
open Crypto.Poly1305.ARM64 (run_append)

variable {base : Word} {s u v : State} {size : Nat}
    {c : Invocation rom base s size}

structure ToCompress (c : Invocation rom base s size) (env : Environment rom base s size) (tick : Nat)
    (u : State) (v : State) : Prop where
  run : Step env tick u (compressTrace base u.sp) v
  call : AtCall c v
  args : CompressArgs base s v size
  intact : Intact c v
  kept : Preserved c u v
  anchor : Anchor s v
  link : v.readReg64 .lr = base + 168#64

theorem launch_compress (env : Environment rom base s size) (tick : Nat)

    (idle : Idle c u) (fit : required ≤ size) (r : Resume s s u) (pc : u.pc = base + 156#64)
    (point : u.readReg64 .x24 = (buffers s size).point.base)
    (output : u.readReg64 .x22 = (buffers s size).dest)
    : ∃ v, ToCompress c env tick u v := by
  let raw := runDecoded (prepareCompress ++ [compressCall]) u
  obtain ⟨args,sp,live,mem,ret⟩ :=
    send_compress (n := size) pc r.stack r.live point output
  obtain ⟨path,rights⟩ := compress_path idle.toIntact pc r.live
  obtain ⟨v,run,proj,same⟩ := move env tick path rights
  obtain ⟨site,stack,alive,regs⟩ := project proj
  have fixed : Anchor s raw := by
    unfold raw
    rw [run_append,prepare_compress_effect u]
    exact ⟨r.thread,r.vectors,r.fpsr,r.x18⟩
  have anchor := fixed.projected proj
  have eq (p : Address) (hit : (scope rom base s size).protected p) :
      v.mem.cells p = u.mem.cells p := (same p hit).symm.trans (congrArg (·.cells p) mem)
  have after := idle.transport eq
  have placed : CompressArgs base s v size := by
    exact ⟨site.trans args.pc,(regs _).trans args.point,(regs _).trans args.output⟩
  have lnk : v.readReg64 .lr = base + 168#64 := (regs _).trans ret
  have aligned : (v.readReg64 .lr).toNat % 4 = 0 := by
    rw [lnk]
    exact c.aligned 168 (by decide)
  exact ⟨v,run,after.enter fit (stack.trans sp) aligned (alive.trans live),placed,
    after.toIntact,Preserved.of_cells c eq,anchor,lnk⟩

#print axioms launch_compress
end Crypto.Kzg.BlobToKzgCommitment.ARM64
