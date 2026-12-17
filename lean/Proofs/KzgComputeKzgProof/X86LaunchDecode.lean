import Proofs.KzgComputeKzgProof.X86Bridge
import Proofs.KzgComputeKzgProof.X86SendDecode
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeKzgProof.X86_64

variable {rom : Crypto.Baseline.Region → Prop}

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open X86
open Crypto.ChaCha20.X86_64 (execute)

variable {profile : Profile} {base : Val} {s u v : Cpu} {size : Nat}
    {c : Invocation rom profile base s size}

structure ToDecode (c : Invocation rom profile base s size) (env : Environment c) (tick : Nat)
    (u : Cpu) (v : Cpu) : Prop where
  run : Step (c := c) env tick u (decodeTrace base (u.regs.get .rsp)) v
  call : AtCall c v
  args : DecodeArgs base s v size
  intact : Intact c v
  kept : Preserved c u v
  anchor : Anchor s v
  link : v.mem.readSize .q (v.regs.get .rsp) = base + 100#64
  setup : v.regs.get .rbx = (buffers s size).settings
  dest : v.regs.get .r14 = (buffers s size).dest
  poly : v.regs.get .r13 = (buffers s size).poly.base
  y : v.regs.get .r15 = (buffers s size).y

theorem launch_decode (env : Environment c) (tick : Nat)

    (idle : Idle c u) (fit : required ≤ size) (r : Resume s s u) (pc : u.rip = base + 85#64)
    (target : canonical (decodeBase base) = true)
    (setup : u.regs.get .rbx = (buffers s size).settings)
    (dest : u.regs.get .r14 = (buffers s size).dest)
    (poly : u.regs.get .r13 = (buffers s size).poly.base)
    (z : u.regs.get .r12 = (buffers s size).z)
    (y : u.regs.get .r15 = (buffers s size).y)
    : ∃ v, ToDecode c env tick u v := by
  let raw := execute (prepareDecode ++ [decodeCall]) u
  obtain ⟨args,sp,live,mem,p_setup,p_dest,p_poly,p_y⟩ :=
    send_decode (n := size) pc r.stack r.live target setup dest poly z y
  have path := decode_path idle.toIntact pc r.live r.stack live
  obtain ⟨m,run,kept⟩ := move c env tick path
  let v : Cpu := {raw with mem := m}
  obtain ⟨after,preserve,lnk⟩ := idle.through (v := raw) (out := v) kept (base + 100#64) mem
  have placed : DecodeArgs base s v size := ⟨args.pc,args.input,args.output⟩
  have stack : v.regs.get .rsp = localStack s := sp
  have ret : v.mem.readSize .q (v.regs.get .rsp) = base + 100#64 := by rw [stack]; exact lnk
  have link : canonical (v.mem.readSize .q (v.regs.get .rsp)) = true := by
    rw [ret]
    exact c.target 100 (by cases profile <;> decide +kernel)
  exact ⟨v,run,after.enter fit stack link live,placed,after.toIntact,preserve,
    ⟨run.platform.trans r.platform⟩,ret,
    p_setup,p_dest,p_poly,p_y⟩

#print axioms launch_decode
end Crypto.Kzg.ComputeKzgProof.X86_64
