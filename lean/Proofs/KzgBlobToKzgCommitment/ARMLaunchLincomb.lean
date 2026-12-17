import Proofs.KzgBlobToKzgCommitment.ARMBridge
import Proofs.KzgBlobToKzgCommitment.ARMLincombPath
import Proofs.KzgBlobToKzgCommitment.ARMForward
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

structure ToLincomb (c : Invocation rom base s size) (env : Environment rom base s size) (tick : Nat)
    (u : State) (v : State) : Prop where
  run : Step env tick u (lincombTrace base u.sp (buffers s size).length.base (buffers s size).arena.base) v
  call : AtCall c v
  args : LincombArgs base s v size
  intact : Intact c v
  kept : Preserved c (annotated s u size) v
  anchor : Anchor s v
  link : v.readReg64 .lr = base + 156#64
  dest : v.readReg64 .x22 = (buffers s size).dest
  point : v.readReg64 .x24 = (buffers s size).point.base

theorem launch_lincomb (env : Environment rom base s size) (tick : Nat)

    (idle : Idle c u) (fit : required ≤ size) (r : Resume s s u) (pc : u.pc = base + 88#64)
    (points : u.readReg64 .x19 = (buffers s size).settings)
    (poly : u.readReg64 .x23 = (buffers s size).poly.base)
    (output : u.readReg64 .x22 = (buffers s size).dest)
    : ∃ v, ToLincomb c env tick u v := by
  let raw := runDecoded (prepareLincomb ++ [lincombCall]) u
  have ready := (c.parent fit).ready
  have lengthPtr : u.readReg64 .x23 + 131216#64 = (buffers s size).length.base := by
    rw [poly]
    simp only [Buffers.poly,Buffers.length,regionSlice,BitVec.add_assoc]
    rfl
  have arenaPtr : u.readReg64 .x23 + 131224#64 = (buffers s size).arena.base := by
    rw [poly]
    simp only [Buffers.poly,Buffers.arena,regionSlice,BitVec.add_assoc]
    rfl
  have length := idle.grant_length ready
  have space := idle.grant_arena ready
  rw [← lengthPtr] at length
  rw [← arenaPtr] at space
  obtain ⟨args,sp,live,mem,ret,dest,point⟩ :=
    send_lincomb (n := size) pc r.stack r.live points poly output length space
  rw [header_eq u poly] at mem
  obtain ⟨path,rights⟩ := lincomb_path idle pc r.live ready poly
  obtain ⟨v,run,proj,same⟩ := move env tick path rights
  obtain ⟨site,stack,alive,regs⟩ := project proj
  have fixed : Anchor s raw := by
    unfold raw
    rw [run_append,prepare_lincomb_effect u length space]
    exact ⟨r.thread,r.vectors,r.fpsr,r.x18⟩
  have anchor := fixed.projected proj
  have eq (p : Address) (hit : (scope rom base s size).protected p) :
      v.mem.cells p = (annotated s u size).mem.cells p := (same p hit).symm.trans (congrArg (·.cells p) mem)
  have after := (idle.annotate ready).transport eq
  have placed : LincombArgs base s v size := by
    refine ⟨site.trans args.pc,?_⟩
    rw [← args.request]
    simp only [G1Lincomb.ARM64.request,regs]
  have lnk : v.readReg64 .lr = base + 156#64 := (regs _).trans ret
  have aligned : (v.readReg64 .lr).toNat % 4 = 0 := by
    rw [lnk]
    exact c.aligned 156 (by decide)
  exact ⟨v,run,after.enter fit (stack.trans sp) aligned (alive.trans live),placed,
    after.toIntact,Preserved.of_cells c eq,anchor,lnk,(regs _).trans dest,(regs _).trans point⟩

#print axioms launch_lincomb
end Crypto.Kzg.BlobToKzgCommitment.ARM64
