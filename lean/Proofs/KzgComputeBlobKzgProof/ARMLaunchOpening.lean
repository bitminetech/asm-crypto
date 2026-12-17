import Proofs.KzgComputeBlobKzgProof.ARMBridge
import Proofs.KzgComputeBlobKzgProof.ARMSendOpening
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.ARM64

variable {rom : Crypto.Baseline.Region → Prop}

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.ARM64.Imported (runDecoded CPUProjection)
open Crypto.Poly1305.ARM64 (run_append)

variable {base : Word} {s u v : State} {size : Nat}
    {c : Invocation rom base s size}

structure ToOpening (c : Invocation rom base s size) (env : Environment rom base s size) (tick : Nat)
    (origin u v : State) : Prop where
  run : Step env tick u (openingTrace base u.sp) v
  call : AtCall c v
  args : OpeningArgs base s v size
  intact : Intact c v
  kept : Preserved c u v
  anchor : Anchor origin v
  link : v.readReg64 .lr = base + 168#64
  dest : v.readReg64 .x23 = (buffers s size).dest
  scalar : v.readReg64 .x25 = (buffers s size).scalar.base

theorem launch_opening {origin : State} (env : Environment rom base s size) (tick : Nat)

    (idle : Idle c u) (fit : required ≤ size) (r : Resume s origin u) (pc : u.pc = base + 140#64)
    (setup : u.readReg64 .x19 = (buffers s size).settings)
    (dest : u.readReg64 .x23 = (buffers s size).dest)
    (poly : u.readReg64 .x24 = (buffers s size).poly.base)
    (scalar : u.readReg64 .x25 = (buffers s size).scalar.base)
    : ∃ v, ToOpening c env tick origin u v := by
  let raw := runDecoded (prepareOpening ++ [openingCall]) u
  obtain ⟨args,sp,live,mem,ret,p_dest,p_scalar⟩ :=
    send_opening (n := size) pc r.stack r.live setup dest poly scalar
  obtain ⟨path,rights⟩ := opening_path idle.toIntact pc r.live
  obtain ⟨v,run,proj,same⟩ := move env tick path rights
  obtain ⟨site,stack,alive,regs⟩ := project proj
  have fixed : Anchor origin raw := by
    unfold raw
    rw [run_append,prepare_opening_effect u]
    exact ⟨r.thread,r.vectors,r.fpsr,r.x18⟩
  have anchor := fixed.projected proj
  have eq (p : Address) (hit : (scope rom base s size).protected p) :
      v.mem.cells p = u.mem.cells p := (same p hit).symm.trans (congrArg (·.cells p) mem)
  have after := idle.transport eq
  have placed : OpeningArgs base s v size := by
    exact ⟨site.trans args.pc,(regs _).trans args.setup,(regs _).trans args.poly,(regs _).trans args.scalar,(regs _).trans args.arena,(regs _).trans args.point,(regs _).trans args.value⟩
  have lnk : v.readReg64 .lr = base + 168#64 := (regs _).trans ret
  have aligned : (v.readReg64 .lr).toNat % 4 = 0 := by
    rw [lnk]
    exact c.aligned 168 (by decide)
  exact ⟨v,run,after.enter fit (stack.trans sp) aligned (alive.trans live),placed,
    after.toIntact,Preserved.of_cells c eq,anchor,lnk,
    (regs _).trans p_dest,(regs _).trans p_scalar⟩

#print axioms launch_opening
end Crypto.Kzg.ComputeBlobKzgProof.ARM64
