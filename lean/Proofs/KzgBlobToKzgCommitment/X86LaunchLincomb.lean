import Proofs.KzgBlobToKzgCommitment.X86Bridge
import Proofs.KzgBlobToKzgCommitment.X86LincombPath
import Proofs.KzgBlobToKzgCommitment.X86Forward
import Proofs.KzgBlobToKzgCommitment.X86Transfer

import Proofs.KzgBlobToKzgCommitment.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.BlobToKzgCommitment.X86_64

variable {rom : Crypto.Baseline.Region → Prop}

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open X86
open Crypto.ChaCha20.X86_64 (execute)

variable {profile : Profile} {base : Val} {s u v : Cpu} {size : Nat}
    {c : Invocation rom profile base s size}

structure ToLincomb (c : Invocation rom profile base s size) (env : Environment c) (tick : Nat)
    (u : Cpu) (v : Cpu) : Prop where
  run : Step (c := c) env tick u (lincombTrace base (u.regs.get .rsp) (buffers s size).length.base (buffers s size).arena.base) v
  call : AtCall c v
  args : LincombArgs base s v size
  intact : Intact c v
  kept : Preserved c (annotated s u size) v
  anchor : Anchor s v
  link : v.mem.readSize .q (v.regs.get .rsp) = base + 147#64
  dest : v.regs.get .r13 = (buffers s size).dest
  point : v.regs.get .r14 = (buffers s size).poly.base

theorem launch_lincomb (env : Environment c) (tick : Nat)

    (idle : Idle c u) (fit : required ≤ size) (r : Resume s s u) (pc : u.rip = base + 80#64)
    (target : canonical (lincombBase base) = true)
    (points : u.regs.get .rbx = (buffers s size).settings)
    (poly : u.regs.get .r14 = (buffers s size).poly.base)
    (output : u.regs.get .r13 = (buffers s size).dest)
    : ∃ v, ToLincomb c env tick u v := by
  let raw := execute (prepareLincomb ++ [lincombCall]) u
  have ready := (c.parent fit).ready
  obtain ⟨args,sp,live,mem,dest,point⟩ :=
    send_lincomb (n := size) pc r.stack r.live target points poly output
  rw [header_eq u poly] at mem
  have path := lincomb_path idle.toIntact pc r.live r.stack ready poly live
  obtain ⟨m,run,kept⟩ := move c env tick path
  let v : Cpu := {raw with mem := m}
  obtain ⟨after,preserve,lnk⟩ := (idle.annotate ready).through (v := raw) (out := v) kept (base + 147#64) mem
  have placed : LincombArgs base s v size := ⟨args.pc,args.request⟩
  have stack : v.regs.get .rsp = localStack s := sp
  have ret : v.mem.readSize .q (v.regs.get .rsp) = base + 147#64 := by rw [stack]; exact lnk
  have link : canonical (v.mem.readSize .q (v.regs.get .rsp)) = true := by
    rw [ret]
    exact c.target 147 (by cases profile <;> decide +kernel)
  exact ⟨v,run,after.enter fit stack link live,placed,after.toIntact,preserve,
    ⟨run.platform.trans r.platform⟩,ret,dest,point⟩

#print axioms launch_lincomb
end Crypto.Kzg.BlobToKzgCommitment.X86_64
