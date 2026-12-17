import Proofs.KzgComputeBlobKzgProof.RISCVHashWrite
import Proofs.KzgComputeBlobKzgProof.RISCVHashPath
import Proofs.KzgComputeBlobKzgProof.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Crypto.Baseline.Region → Prop}

open Crypto.RISCV64.SailPort
open Crypto.RISCV64 (Reg reg_put reg_advance)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (runCode run_append near_call_reg)

variable {base : Addr} {s u v : CPU} {size : Nat}
    {c : Invocation rom base s size}

structure ToHash (c : Invocation rom base s size) (env : Environment rom base s size) (tick : Nat)
    (m : Machine) (u : CPU) (last : Machine) (v : CPU) : Prop where
  run : Step env tick m u (hashTrace base (buffers s size).transcript.base) last v
  call : AtCall c v
  args : HashArgs base s v size
  intact : Intact c v
  header : v.mem.read64 (buffers s size).transcript.base = 131240#64
  preserved : Preserved c (annotate s u size) v
  anchor : Anchor s v
  link : v.reg 1#5 = base + 118#64
  setup : v.reg 9#5 = (buffers s size).settings
  poly : v.reg 22#5 = (buffers s size).poly.base
  blob : v.reg 18#5 = (buffers s size).input.base
  commitment : v.reg 19#5 = (buffers s size).encoded.base
  dest : v.reg 21#5 = (buffers s size).output.base
  scalar : v.reg 23#5 = (buffers s size).scalar.base

theorem launch_hash (env : Environment rom base s size) (tick : Nat)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m u)
    (idle : Idle c u) (fit : required ≤ size) (r : Resume s s u) (pc : u.pc = base + 92#64)
    (points : u.reg 9#5 = (buffers s size).settings)
    (atPoly : u.reg 22#5 = (buffers s size).poly.base)
    (r0 : u.reg 18#5 = (buffers s size).input.base)
    (comm : u.reg 19#5 = (buffers s size).encoded.base)
    (r1 : u.reg 23#5 = (buffers s size).scalar.base)
    (r2 : u.reg 21#5 = (buffers s size).output.base)
    : ∃ last v, ToHash c env tick m u last v := by
  have ready := (c.parent fit).ready
  have annotated := idle.annotate_header ready
  let raw := runCode (prepareHash ++ [hashCall]) u
  obtain ⟨args,mem,ret,blob,key,dest,poly,p,setup⟩ :=
    send_hash (n := size) pc r.stack r0 comm r1 r2
  obtain ⟨path,rights⟩ := hash_path idle pc ready r1
  obtain ⟨last,v,run,same,_⟩ := move c env tick board view idle.toIntact.code path rights
  have regs (i : Reg) : v.reg i = raw.reg i := by unfold CPU.reg; rw [← same.registers]
  have site : v.pc = raw.pc := same.pc.symm
  have anchor : Anchor s v := by
    refine ⟨(regs _).trans ?_,(regs _).trans ?_⟩
    all_goals
      unfold raw
      rw [run_append,prepare_hash_effect u]
      change (hashCall.step (hashReady u)).reg _ = _
      rw [hashCall,near_call_reg]
      simp (config := {decide := true}) [reg_put,reg_advance,hashReady,r.gp,r.tp]
  have eq (p : Address) (hit : (scope rom base s size).protected p) :
      v.mem.cells p = (annotate s u size).mem.cells p := (same.memory p hit).symm.trans (congrArg (·.cells p) mem)
  have after := annotated.transport eq
  have placed : HashArgs base s v size :=
    ⟨site.trans args.pc,(regs _).trans args.stack,
      (regs _).trans args.input,(regs _).trans args.key,
      (regs _).trans args.work,(regs _).trans args.digest⟩
  have lnk : v.reg 1#5 = base + 118#64 := (regs _).trans ret
  have aligned : (v.reg 1#5).toNat % 2 = 0 := by
    rw [lnk]
    exact c.aligned 118 (by decide)
  exact ⟨last,v,run,after.enter fit placed.stack aligned,placed,
    after.toIntact,read_header c ready (fun p hit => eq p (.inr (.inr (.inl hit)))),Preserved.of_cells c eq,anchor,lnk,(regs _).trans (setup.trans points),(regs _).trans (p.trans atPoly),(regs _).trans blob,(regs _).trans key,(regs _).trans dest,(regs _).trans poly⟩

#print axioms launch_hash

end Crypto.Kzg.ComputeBlobKzgProof.RISCV64
