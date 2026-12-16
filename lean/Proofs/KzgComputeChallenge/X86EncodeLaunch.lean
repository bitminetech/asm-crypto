import Proofs.KzgComputeChallenge.X86EncodePath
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

structure ToEncode (c : Invocation rom profile base s size) (env : Environment c) (tick : Nat)
    (u : Cpu) (v : Cpu) : Prop where
  run : Step (c := c) env tick u (encodeTrace base (u.regs.get .rsp)) v
  call : AtCall c v
  args : EncodeArgs base s v size
  intact : Intact c v
  kept : Preserved c u v
  anchor : Anchor s v
  link : v.mem.readSize .q (v.regs.get .rsp) = base + 144#64

theorem launch_encode (env : Environment c) (tick : Nat)

    (entry : canonical (encodeBase base) = true)
    (idle : Idle c u) (fit : required ≤ size) (r : Resume s s u) (pc : u.rip = base + 128#64)
    (r1 : u.regs.get .r14 = (buffers s size).poly.base)
    (r2 : u.regs.get .r13 = (buffers s size).output.base)
    : ∃ v, ToEncode c env tick u v := by
  let raw := execute (prepareEncode ++ [encodeCall]) u
  obtain ⟨args,live,mem⟩ :=
    send_encode (n := size) pc r.stack r.live entry r1 r2
  have path := encode_path idle.toIntact pc r.live r.stack live
  obtain ⟨m,run,kept⟩ := move c env tick path
  let v : Cpu := {raw with mem := m}
  obtain ⟨after,preserve,lnk⟩ := idle.through (v := raw) (out := v) kept (base + 144#64) mem
  have placed : EncodeArgs base s v size := ⟨args.pc,args.stack,args.input,args.dest⟩
  have ret : v.mem.readSize .q (v.regs.get .rsp) = base + 144#64 := by rw [placed.stack]; exact lnk
  have target : canonical (v.mem.readSize .q (v.regs.get .rsp)) = true := by
    rw [ret]
    exact c.target 144 (by cases profile <;> decide +kernel)
  exact ⟨v,run,after.enter fit placed.stack target live,placed,after.toIntact,preserve,
    ⟨run.platform.trans r.platform⟩,ret⟩

#print axioms launch_encode

end Crypto.Kzg.ComputeChallenge.X86_64
