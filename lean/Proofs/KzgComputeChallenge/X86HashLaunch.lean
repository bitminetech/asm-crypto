import Proofs.KzgComputeChallenge.X86HashWrite
import Proofs.KzgComputeChallenge.X86HashPath
import Proofs.KzgComputeChallenge.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeChallenge.X86_64

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Crypto.Baseline.Region → Prop}

open X86
open Crypto.ChaCha20.X86_64 (execute)

variable {profile : Profile} {base : Val} {s u v : Cpu} {size : Nat}
    {c : Invocation rom profile base s size}

structure ToHash (c : Invocation rom profile base s size) (env : Environment c) (tick : Nat)
    (u : Cpu) (v : Cpu) : Prop where
  run : Step (c := c) env tick u (hashTrace base (u.regs.get .rsp) (buffers s size).transcript.base) v
  call : AtCall c v
  args : HashArgs base s v size
  intact : Intact c v
  header : v.mem.readSize .q (buffers s size).transcript.base = 131240#64
  anchor : Anchor s v
  link : v.mem.readSize .q (v.regs.get .rsp) = base + 128#64
  blob : v.regs.get .rbx = (buffers s size).input.base
  commitment : v.regs.get .rbp = (buffers s size).commit.base
  dest : v.regs.get .r13 = (buffers s size).output.base
  poly : v.regs.get .r14 = (buffers s size).poly.base

theorem launch_hash (env : Environment c) (tick : Nat)

    (entry : canonical (hashBase base) = true)
    (idle : Idle c u) (fit : required ≤ size) (r : Resume s s u) (pc : u.rip = base + 96#64)
    (r0 : u.regs.get .rbx = (buffers s size).input.base)
    (comm : u.regs.get .rbp = (buffers s size).commit.base)
    (r1 : u.regs.get .r14 = (buffers s size).poly.base)
    (r2 : u.regs.get .r13 = (buffers s size).output.base)
    : ∃ v, ToHash c env tick u v := by
  have ready := (c.parent fit).ready
  have annotated := idle.annotate_header ready
  let raw := execute (prepareHash ++ [hashCall]) u
  obtain ⟨args,live,mem,blob,key,dest,poly⟩ :=
    send_hash (n := size) pc r.stack r.live entry r0 comm r1 r2
  have path := hash_path idle.toIntact pc r.live r.stack ready r1 live
  obtain ⟨m,run,kept⟩ := move c env tick path
  let v : Cpu := {raw with mem := m}
  obtain ⟨after,preserve,lnk⟩ := annotated.through (v := raw) (out := v) kept (base + 128#64) mem
  have placed : HashArgs base s v size := ⟨args.pc,args.stack,args.input,args.key,args.work,args.digest⟩
  have ret : v.mem.readSize .q (v.regs.get .rsp) = base + 128#64 := by rw [placed.stack]; exact lnk
  have target : canonical (v.mem.readSize .q (v.regs.get .rsp)) = true := by
    rw [ret]
    exact c.target 128 (by cases profile <;> decide +kernel)
  exact ⟨v,run,after.enter fit placed.stack target live,placed,after.toIntact,read_header c ready preserve.scratch,
    ⟨run.platform.trans r.platform⟩,ret,blob,key,dest,poly⟩

#print axioms launch_hash

end Crypto.Kzg.ComputeChallenge.X86_64
