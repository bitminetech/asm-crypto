import Proofs.KzgComputeCellsAndKzgProofs.ARMBridge
import Proofs.KzgComputeCellsAndKzgProofs.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64

variable {rom : Crypto.Baseline.Region → Prop}
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.ARM64.Imported (runDecoded CPUProjection)
open Crypto.Poly1305.ARM64 (run_append)

variable {base : Word} {s u v : State} {size : Nat}
    {c : Invocation rom base s size}

structure ToParse (c : Invocation rom base s size) (env : Environment rom base s size) (tick : Nat)
    (u : State) (v : State) : Prop where
  run : Step env tick u (parseTrace base u.sp) v
  call : AtCall c v
  args : ParseArgs base s v size
  intact : Intact c v
  kept : Preserved c u v
  anchor : Anchor s v
  link : v.readReg64 .lr = base + 88#64
  setup : v.readReg64 .x19 = (buffers s size).setup.base
  dest : v.readReg64 .x22 = (buffers s size).output.base
  proofs : v.readReg64 .x23 = (buffers s size).out.base
  poly : v.readReg64 .x24 = (buffers s size).poly.base

theorem launch_parse (env : Environment rom base s size) (tick : Nat)

    (idle : Idle c u) (fit : required ≤ size) (r : Resume s s u) (pc : u.pc = base + 68#64)
    (r0 : u.readReg64 .x19 = (buffers s size).setup.base)
    (r1 : u.readReg64 .x20 = (buffers s size).input.base)
    (r2 : u.readReg64 .x21 = (buffers s size).scratch.base)
    (r3 : u.readReg64 .x22 = (buffers s size).output.base)
    (r4 : u.readReg64 .x23 = (buffers s size).out.base)
    : ∃ v, ToParse c env tick u v := by
  let raw := runDecoded (prepareParse ++ [parseCall]) u
  obtain ⟨args,live,mem,ret,setup,dest,proofs,poly⟩ :=
    send_parse (n := size) pc r.stack r.live r0 r1 r2 r3 r4
  obtain ⟨path,rights⟩ := parse_path idle.toIntact pc r.live
  obtain ⟨v,run,proj,same⟩ := move env tick path rights
  obtain ⟨site,stack,alive,regs⟩ := project proj
  have fixed : Anchor s raw := by
    unfold raw
    rw [run_append,prepare_parse_effect u]
    exact ⟨r.thread,r.vectors,r.fpsr,r.x18⟩
  have anchor := fixed.projected proj
  have eq (p : Address) (hit : (scope rom base s size).protected p) :
      v.mem.cells p = u.mem.cells p := (same p hit).symm.trans (congrArg (·.cells p) mem)
  have after := idle.transport eq
  have placed : ParseArgs base s v size :=
    ⟨site.trans args.pc,stack.trans args.stack,
      (regs _).trans args.input,(regs _).trans args.count,(regs _).trans args.poly⟩
  have lnk : v.readReg64 .lr = base + 88#64 := (regs _).trans ret
  have aligned : (v.readReg64 .lr).toNat % 4 = 0 := by
    rw [lnk]
    exact c.aligned 88 (by decide)
  exact ⟨v,run,after.enter fit placed.stack aligned (alive.trans live),placed,
    after.toIntact,Preserved.of_cells c eq,anchor,lnk, (regs _).trans setup,(regs _).trans dest,(regs _).trans proofs,(regs _).trans poly⟩

#print axioms launch_parse

structure ToCoeff (c : Invocation rom base s size) (env : Environment rom base s size) (tick : Nat)
    (u : State) (v : State) : Prop where
  run : Step env tick u (coeffTrace base u.sp) v
  call : AtCall c v
  args : CoeffArgs base s v size
  intact : Intact c v
  kept : Preserved c u v
  anchor : Anchor s v
  link : v.readReg64 .lr = base + 104#64
  setup : v.readReg64 .x19 = (buffers s size).setup.base
  dest : v.readReg64 .x22 = (buffers s size).output.base
  proofs : v.readReg64 .x23 = (buffers s size).out.base
  poly : v.readReg64 .x24 = (buffers s size).poly.base

theorem launch_coeff (env : Environment rom base s size) (tick : Nat)

    (idle : Idle c u) (fit : required ≤ size) (r : Resume s s u) (pc : u.pc = base + 92#64)
    (r0 : u.readReg64 .x19 = (buffers s size).setup.base)
    (r3 : u.readReg64 .x22 = (buffers s size).output.base)
    (r4 : u.readReg64 .x23 = (buffers s size).out.base)
    (r5 : u.readReg64 .x24 = (buffers s size).poly.base)
    : ∃ v, ToCoeff c env tick u v := by
  let raw := runDecoded (prepareCoeff ++ [coeffCall]) u
  obtain ⟨args,live,mem,ret,setup,dest,proofs,poly⟩ :=
    send_coeff (n := size) pc r.stack r.live r0 r3 r4 r5
  obtain ⟨path,rights⟩ := coeff_path idle.toIntact pc r.live
  obtain ⟨v,run,proj,same⟩ := move env tick path rights
  obtain ⟨site,stack,alive,regs⟩ := project proj
  have fixed : Anchor s raw := by
    unfold raw
    rw [run_append,prepare_coeff_effect u]
    exact ⟨r.thread,r.vectors,r.fpsr,r.x18⟩
  have anchor := fixed.projected proj
  have eq (p : Address) (hit : (scope rom base s size).protected p) :
      v.mem.cells p = u.mem.cells p := (same p hit).symm.trans (congrArg (·.cells p) mem)
  have after := idle.transport eq
  have placed : CoeffArgs base s v size :=
    ⟨site.trans args.pc,stack.trans args.stack,
      (regs _).trans args.poly,(regs _).trans args.inverseRoots⟩
  have lnk : v.readReg64 .lr = base + 104#64 := (regs _).trans ret
  have aligned : (v.readReg64 .lr).toNat % 4 = 0 := by
    rw [lnk]
    exact c.aligned 104 (by decide)
  exact ⟨v,run,after.enter fit placed.stack aligned (alive.trans live),placed,
    after.toIntact,Preserved.of_cells c eq,anchor,lnk, (regs _).trans setup,(regs _).trans dest,(regs _).trans proofs,(regs _).trans poly⟩

#print axioms launch_coeff

structure ToFk20 (c : Invocation rom base s size) (env : Environment rom base s size) (tick : Nat)
    (u : State) (v : State) : Prop where
  run : Step env tick u (fk20Trace base u.sp) v
  call : AtCall c v
  args : Fk20Args base s v size
  intact : Intact c v
  kept : Preserved c u v
  anchor : Anchor s v
  link : v.readReg64 .lr = base + 128#64

theorem launch_fk20 (env : Environment rom base s size) (tick : Nat)

    (idle : Idle c u) (fit : required ≤ size) (r : Resume s s u) (pc : u.pc = base + 104#64)
    (r0 : u.readReg64 .x19 = (buffers s size).setup.base)
    (r3 : u.readReg64 .x22 = (buffers s size).output.base)
    (r4 : u.readReg64 .x23 = (buffers s size).out.base)
    (r5 : u.readReg64 .x24 = (buffers s size).poly.base)
    : ∃ v, ToFk20 c env tick u v := by
  let raw := runDecoded (prepareFk20 ++ [fk20Call]) u
  obtain ⟨args,live,mem,ret⟩ :=
    send_fk20 (n := size) pc r.stack r.live r0 r3 r4 r5
  obtain ⟨path,rights⟩ := fk20_path idle.toIntact pc r.live
  obtain ⟨v,run,proj,same⟩ := move env tick path rights
  obtain ⟨site,stack,alive,regs⟩ := project proj
  have fixed : Anchor s raw := by
    unfold raw
    rw [run_append,prepare_fk20_effect u]
    exact ⟨r.thread,r.vectors,r.fpsr,r.x18⟩
  have anchor := fixed.projected proj
  have eq (p : Address) (hit : (scope rom base s size).protected p) :
      v.mem.cells p = u.mem.cells p := (same p hit).symm.trans (congrArg (·.cells p) mem)
  have after := idle.transport eq
  have placed : Fk20Args base s v size :=
    ⟨site.trans args.pc,stack.trans args.stack,
      (regs _).trans args.setup,(regs _).trans args.poly,(regs _).trans args.arena,(regs _).trans args.output,(regs _).trans args.out⟩
  have lnk : v.readReg64 .lr = base + 128#64 := (regs _).trans ret
  have aligned : (v.readReg64 .lr).toNat % 4 = 0 := by
    rw [lnk]
    exact c.aligned 128 (by decide)
  exact ⟨v,run,after.enter fit placed.stack aligned (alive.trans live),placed,
    after.toIntact,Preserved.of_cells c eq,anchor,lnk⟩

#print axioms launch_fk20

end Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64
