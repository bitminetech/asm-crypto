import Proofs.KzgComputeBlobKzgProof.ARMHashWrite
import Proofs.KzgComputeBlobKzgProof.ARMHashPath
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

structure ToHash (c : Invocation rom base s size) (env : Environment rom base s size) (tick : Nat)
    (u : State) (v : State) : Prop where
  run : Step env tick u (hashTrace base u.sp (buffers s size).transcript.base) v
  call : AtCall c v
  args : HashArgs base s v size
  intact : Intact c v
  header : v.mem.read64 (buffers s size).transcript.base = 131240#64
  preserved : Preserved c (annotate s u size) v
  anchor : Anchor s v
  link : v.readReg64 .lr = base + 140#64
  setup : v.readReg64 .x19 = (buffers s size).settings
  poly : v.readReg64 .x24 = (buffers s size).poly.base
  blob : v.readReg64 .x20 = (buffers s size).input.base
  commitment : v.readReg64 .x21 = (buffers s size).encoded.base
  dest : v.readReg64 .x23 = (buffers s size).output.base
  scalar : v.readReg64 .x25 = (buffers s size).scalar.base

theorem launch_hash (env : Environment rom base s size) (tick : Nat)

    (idle : Idle c u) (fit : required ≤ size) (r : Resume s s u) (pc : u.pc = base + 108#64)
    (points : u.readReg64 .x19 = (buffers s size).settings)
    (atPoly : u.readReg64 .x24 = (buffers s size).poly.base)
    (r0 : u.readReg64 .x20 = (buffers s size).input.base)
    (comm : u.readReg64 .x21 = (buffers s size).encoded.base)
    (r1 : u.readReg64 .x25 = (buffers s size).scalar.base)
    (r2 : u.readReg64 .x23 = (buffers s size).output.base)
    : ∃ v, ToHash c env tick u v := by
  have ready := (c.parent fit).ready
  have annotated := idle.annotate_header ready
  have grant : u.mem.canWrite (u.readReg64 .x25 + 208#64) 8 = true := by
    rw [r1]
    have addr : (buffers s size).scalar.base + 208#64 = (buffers s size).transcript.base := by
      simp only [Buffers.scalar,Buffers.transcript,regionSlice,BitVec.add_assoc]
      rfl
    rw [addr]
    exact idle.grant ready
  let raw := runDecoded (prepareHash ++ [hashCall]) u
  obtain ⟨args,live,mem,ret,blob,key,dest,poly,p,setup⟩ :=
    send_hash (n := size) pc r.stack r.live grant r0 comm r1 r2
  obtain ⟨path,rights⟩ := hash_path idle pc r.live ready r1
  obtain ⟨v,run,proj,same⟩ := move env tick path rights
  obtain ⟨site,stack,alive,regs⟩ := project proj
  have fixed : Anchor s raw := by
    unfold raw
    rw [run_append,prepare_hash_effect u grant]
    exact ⟨r.thread,r.vectors,r.fpsr,r.x18⟩
  have anchor := fixed.projected proj
  have eq (p : Address) (hit : (scope rom base s size).protected p) :
      v.mem.cells p = (annotate s u size).mem.cells p := (same p hit).symm.trans (congrArg (·.cells p) mem)
  have after := annotated.transport eq
  have placed : HashArgs base s v size :=
    ⟨site.trans args.pc,stack.trans args.stack,
      (regs _).trans args.input,(regs _).trans args.key,
      (regs _).trans args.work,(regs _).trans args.digest⟩
  have lnk : v.readReg64 .lr = base + 140#64 := (regs _).trans ret
  have aligned : (v.readReg64 .lr).toNat % 4 = 0 := by
    rw [lnk]
    exact c.aligned 140 (by decide)
  exact ⟨v,run,after.enter fit placed.stack aligned (alive.trans live),placed,
    after.toIntact,read_header c ready (fun p hit => eq p (.inr (.inr (.inl hit)))),Preserved.of_cells c eq,anchor,lnk,(regs _).trans (setup.trans points),(regs _).trans (p.trans atPoly),(regs _).trans blob,(regs _).trans key,(regs _).trans dest,(regs _).trans poly⟩

#print axioms launch_hash

end Crypto.Kzg.ComputeBlobKzgProof.ARM64
