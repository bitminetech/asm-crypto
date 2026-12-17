import Proofs.KzgComputeKzgProof.ARMBridge
import Proofs.KzgComputeKzgProof.ARMSendEncode
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeKzgProof.ARM64

variable {rom : Crypto.Baseline.Region → Prop}

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.ARM64.Imported (runDecoded CPUProjection)
open Crypto.Poly1305.ARM64 (run_append)

variable {base : Word} {s u v : State} {size : Nat}
    {c : Invocation rom base s size}

structure ToEncode (c : Invocation rom base s size) (env : Environment rom base s size) (tick : Nat)
    (u : State) (v : State) : Prop where
  run : Step env tick u (encodeTrace base u.sp) v
  call : AtCall c v
  args : EncodeArgs base s v size
  intact : Intact c v
  kept : Preserved c u v
  anchor : Anchor s v
  link : v.readReg64 .lr = base + 168#64

theorem launch_encode (env : Environment rom base s size) (tick : Nat)

    (idle : Idle c u) (fit : required ≤ size) (r : Resume s s u) (pc : u.pc = base + 156#64)
    (y : u.readReg64 .x24 = (buffers s size).y)
    (scalar : u.readReg64 .x26 = (buffers s size).scalar.base)
    : ∃ v, ToEncode c env tick u v := by
  let raw := runDecoded (prepareEncode ++ [encodeCall]) u
  obtain ⟨args,sp,live,mem,ret⟩ :=
    send_encode (n := size) pc r.stack r.live y scalar
  obtain ⟨path,rights⟩ := encode_path idle.toIntact pc r.live
  obtain ⟨v,run,proj,same⟩ := move env tick path rights
  obtain ⟨site,stack,alive,regs⟩ := project proj
  have fixed : Anchor s raw := by
    unfold raw
    rw [run_append,prepare_encode_effect u]
    exact ⟨r.thread,r.vectors,r.fpsr,r.x18⟩
  have anchor := fixed.projected proj
  have eq (p : Address) (hit : (scope rom base s size).protected p) :
      v.mem.cells p = u.mem.cells p := (same p hit).symm.trans (congrArg (·.cells p) mem)
  have after := idle.transport eq
  have placed : EncodeArgs base s v size := by
    exact ⟨site.trans args.pc,(regs _).trans args.input,(regs _).trans args.output⟩
  have lnk : v.readReg64 .lr = base + 168#64 := (regs _).trans ret
  have aligned : (v.readReg64 .lr).toNat % 4 = 0 := by
    rw [lnk]
    exact c.aligned 168 (by decide)
  exact ⟨v,run,after.enter fit (stack.trans sp) aligned (alive.trans live),placed,
    after.toIntact,Preserved.of_cells c eq,anchor,lnk⟩

#print axioms launch_encode
end Crypto.Kzg.ComputeKzgProof.ARM64
