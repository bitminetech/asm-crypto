import Proofs.KzgBlobToKzgCommitment.X86Bridge
import Proofs.KzgBlobToKzgCommitment.X86CompressPath
import Proofs.KzgBlobToKzgCommitment.X86LastCall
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

structure ToCompress (c : Invocation rom profile base s size) (env : Environment c) (tick : Nat)
    (u : Cpu) (v : Cpu) : Prop where
  run : Step (c := c) env tick u (compressTrace base (u.regs.get .rsp)) v
  call : AtCall c v
  args : CompressArgs base s v size
  intact : Intact c v
  kept : Preserved c u v
  anchor : Anchor s v
  link : v.mem.readSize .q (v.regs.get .rsp) = base + 163#64

theorem launch_compress (env : Environment c) (tick : Nat)

    (idle : Idle c u) (fit : required ≤ size) (r : Resume s s u) (pc : u.rip = base + 147#64)
    (target : canonical (compressBase base) = true)
    (poly : u.regs.get .r14 = (buffers s size).poly.base)
    (output : u.regs.get .r13 = (buffers s size).dest)
    : ∃ v, ToCompress c env tick u v := by
  let raw := execute (prepareCompress ++ [compressCall]) u
  obtain ⟨args,sp,live,mem⟩ :=
    send_compress (n := size) pc r.stack r.live target poly output
  have path := compress_path idle.toIntact pc r.live r.stack live
  obtain ⟨m,run,kept⟩ := move c env tick path
  let v : Cpu := {raw with mem := m}
  obtain ⟨after,preserve,lnk⟩ := idle.through (v := raw) (out := v) kept (base + 163#64) mem
  have placed : CompressArgs base s v size := ⟨args.pc,args.point,args.output⟩
  have stack : v.regs.get .rsp = localStack s := sp
  have ret : v.mem.readSize .q (v.regs.get .rsp) = base + 163#64 := by rw [stack]; exact lnk
  have link : canonical (v.mem.readSize .q (v.regs.get .rsp)) = true := by
    rw [ret]
    exact c.target 163 (by cases profile <;> decide +kernel)
  exact ⟨v,run,after.enter fit stack link live,placed,after.toIntact,preserve,
    ⟨run.platform.trans r.platform⟩,ret⟩

#print axioms launch_compress
end Crypto.Kzg.BlobToKzgCommitment.X86_64
