import Proofs.KzgComputeBlobKzgProof.ARMValidatePath
import Proofs.KzgComputeBlobKzgProof.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.ARM64

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Crypto.Baseline.Region → Prop}

open Crypto.ARM64.Imported (runDecoded CPUProjection)
open Crypto.Poly1305.ARM64 (run_append)

variable {base : Word} {s u v : State} {size : Nat}
    {c : Invocation rom base s size}

structure ToValidate (c : Invocation rom base s size) (env : Environment rom base s size) (tick : Nat)
    (u : State) (v : State) : Prop where
  run : Step env tick u (validateTrace base u.sp) v
  call : AtCall c v
  args : ValidateArgs base s v size
  intact : Intact c v
  kept : Preserved c u v
  anchor : Anchor s v
  link : v.readReg64 .lr = base + 84#64
  setup : v.readReg64 .x19 = (buffers s size).settings
  scalar : v.readReg64 .x25 = (buffers s size).scalar.base
  blob : v.readReg64 .x20 = (buffers s size).input.base
  commitment : v.readReg64 .x21 = (buffers s size).encoded.base
  dest : v.readReg64 .x23 = (buffers s size).output.base
  poly : v.readReg64 .x24 = (buffers s size).poly.base

theorem launch_validate (env : Environment rom base s size) (tick : Nat)

    (idle : Idle c u) (fit : required ≤ size) (r : Resume s s u) (pc : u.pc = base + 64#64)
    (points : u.readReg64 .x19 = (buffers s size).settings)
    (r0 : u.readReg64 .x20 = (buffers s size).input.base)
    (comm : u.readReg64 .x21 = (buffers s size).encoded.base)
    (r1 : u.readReg64 .x22 = (buffers s size).scratch.base)
    (r2 : u.readReg64 .x23 = (buffers s size).output.base)
    : ∃ v, ToValidate c env tick u v := by
  let raw := runDecoded (prepareValidate ++ [validateCall]) u
  obtain ⟨args,live,mem,ret,blob,key,dest,poly,z,setup⟩ :=
    send_validate (n := size) pc r.stack r.live r0 comm r1 r2
  obtain ⟨path,rights⟩ := validate_path idle.toIntact pc r.live
  obtain ⟨v,run,proj,same⟩ := move env tick path rights
  obtain ⟨site,stack,alive,regs⟩ := project proj
  have fixed : Anchor s raw := by
    unfold raw
    rw [run_append,prepare_validate_effect u]
    exact ⟨r.thread,r.vectors,r.fpsr,r.x18⟩
  have anchor := fixed.projected proj
  have eq (p : Address) (hit : (scope rom base s size).protected p) :
      v.mem.cells p = u.mem.cells p := (same p hit).symm.trans (congrArg (·.cells p) mem)
  have after := idle.transport eq
  have placed : ValidateArgs base s v size :=
    ⟨site.trans args.pc,stack.trans args.stack,
      (regs _).trans args.input,(regs _).trans args.point⟩
  have lnk : v.readReg64 .lr = base + 84#64 := (regs _).trans ret
  have aligned : (v.readReg64 .lr).toNat % 4 = 0 := by
    rw [lnk]
    exact c.aligned 84 (by decide)
  exact ⟨v,run,after.enter fit placed.stack aligned (alive.trans live),placed,
    after.toIntact,Preserved.of_cells c eq,anchor,lnk,(regs _).trans (setup.trans points),(regs _).trans z,(regs _).trans blob,(regs _).trans key,(regs _).trans dest,(regs _).trans poly⟩

#print axioms launch_validate

end Crypto.Kzg.ComputeBlobKzgProof.ARM64
