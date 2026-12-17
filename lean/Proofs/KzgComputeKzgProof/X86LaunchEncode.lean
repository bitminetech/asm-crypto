import Proofs.KzgComputeKzgProof.X86Bridge
import Proofs.KzgComputeKzgProof.X86SendEncode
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

structure ToEncode (c : Invocation rom profile base s size) (env : Environment c) (tick : Nat)
    (u : Cpu) (v : Cpu) : Prop where
  run : Step (c := c) env tick u (encodeTrace base (u.regs.get .rsp)) v
  call : AtCall c v
  args : EncodeArgs base s v size
  intact : Intact c v
  kept : Preserved c u v
  anchor : Anchor s v
  link : v.mem.readSize .q (v.regs.get .rsp) = base + 174#64

theorem launch_encode (env : Environment c) (tick : Nat)

    (idle : Idle c u) (fit : required ≤ size) (r : Resume s s u) (pc : u.rip = base + 159#64)
    (target : canonical (encodeBase base) = true)
    (y : u.regs.get .r15 = (buffers s size).y)
    (poly : u.regs.get .r13 = (buffers s size).poly.base)
    : ∃ v, ToEncode c env tick u v := by
  let raw := execute (prepareEncode ++ [encodeCall]) u
  obtain ⟨args,sp,live,mem⟩ :=
    send_encode (n := size) pc r.stack r.live target y poly
  have path := encode_path idle.toIntact pc r.live r.stack live
  obtain ⟨m,run,kept⟩ := move c env tick path
  let v : Cpu := {raw with mem := m}
  obtain ⟨after,preserve,lnk⟩ := idle.through (v := raw) (out := v) kept (base + 174#64) mem
  have placed : EncodeArgs base s v size := ⟨args.pc,args.input,args.output⟩
  have stack : v.regs.get .rsp = localStack s := sp
  have ret : v.mem.readSize .q (v.regs.get .rsp) = base + 174#64 := by rw [stack]; exact lnk
  have link : canonical (v.mem.readSize .q (v.regs.get .rsp)) = true := by
    rw [ret]
    exact c.target 174 (by cases profile <;> decide +kernel)
  exact ⟨v,run,after.enter fit stack link live,placed,after.toIntact,preserve,
    ⟨run.platform.trans r.platform⟩,ret⟩

#print axioms launch_encode
end Crypto.Kzg.ComputeKzgProof.X86_64
