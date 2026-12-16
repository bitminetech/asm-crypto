import Proofs.KzgComputeChallenge.X86ValidatePath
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

structure ToValidate (c : Invocation rom profile base s size) (env : Environment c) (tick : Nat)
    (u : Cpu) (v : Cpu) : Prop where
  run : Step (c := c) env tick u (validateTrace base (u.regs.get .rsp)) v
  call : AtCall c v
  args : ValidateArgs base s v size
  intact : Intact c v
  kept : Preserved c u v
  anchor : Anchor s v
  link : v.mem.readSize .q (v.regs.get .rsp) = base + 91#64
  blob : v.regs.get .rbx = (buffers s size).input.base
  commitment : v.regs.get .rbp = (buffers s size).commit.base
  dest : v.regs.get .r13 = (buffers s size).output.base
  poly : v.regs.get .r14 = (buffers s size).poly.base

theorem launch_validate (env : Environment c) (tick : Nat)

    (entry : canonical (validateBase base) = true)
    (idle : Idle c u) (fit : required ≤ size) (r : Resume s s u) (pc : u.rip = base + 76#64)
    (r0 : u.regs.get .rbx = (buffers s size).input.base)
    (comm : u.regs.get .rbp = (buffers s size).commit.base)
    (r1 : u.regs.get .r14 = (buffers s size).poly.base)
    (r2 : u.regs.get .r13 = (buffers s size).output.base)
    : ∃ v, ToValidate c env tick u v := by
  let raw := execute (prepareValidate ++ [validateCall]) u
  obtain ⟨args,live,mem,blob,key,dest,poly⟩ :=
    send_validate (n := size) pc r.stack r.live entry r0 comm r1 r2
  have path := validate_path idle.toIntact pc r.live r.stack live
  obtain ⟨m,run,kept⟩ := move c env tick path
  let v : Cpu := {raw with mem := m}
  obtain ⟨after,preserve,lnk⟩ := idle.through (v := raw) (out := v) kept (base + 91#64) mem
  have placed : ValidateArgs base s v size := ⟨args.pc,args.stack,args.input,args.point⟩
  have ret : v.mem.readSize .q (v.regs.get .rsp) = base + 91#64 := by rw [placed.stack]; exact lnk
  have target : canonical (v.mem.readSize .q (v.regs.get .rsp)) = true := by
    rw [ret]
    exact c.target 91 (by cases profile <;> decide +kernel)
  exact ⟨v,run,after.enter fit placed.stack target live,placed,after.toIntact,preserve,
    ⟨run.platform.trans r.platform⟩,ret,blob,key,dest,poly⟩

#print axioms launch_validate

end Crypto.Kzg.ComputeChallenge.X86_64
