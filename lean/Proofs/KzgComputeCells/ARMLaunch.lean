import Proofs.KzgComputeCells.ARMBridge
import Proofs.KzgComputeCells.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCells.ARM64

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.ARM64.Imported (runDecoded CPUProjection)
open Crypto.Poly1305.ARM64 (run_append)

variable {base : Word} {s u v : State} {size : Nat}
    {c : Invocation base s size}

structure ToParse (c : Invocation base s size) (env : Environment base s size) (tick : Nat)
    (u : State) (v : State) : Prop where
  run : Step env tick u (parseTrace base u.sp) v
  call : AtCall c v
  args : ParseArgs base s v size
  intact : Intact c v
  kept : Preserved c u v
  anchor : Anchor s v
  link : v.readReg64 .lr = base + 80#64
  dest : v.readReg64 .x21 = (buffers s size).output.base
  poly : v.readReg64 .x22 = (buffers s size).poly.base

theorem launch_parse (env : Environment base s size) (tick : Nat)

    (idle : Idle c u) (fit : required ≤ size) (r : Resume s s u) (pc : u.pc = base + 60#64)
    (r0 : u.readReg64 .x19 = (buffers s size).input.base)
    (r1 : u.readReg64 .x20 = (buffers s size).scratch.base)
    (r2 : u.readReg64 .x21 = (buffers s size).output.base)
    : ∃ v, ToParse c env tick u v := by
  let raw := runDecoded (prepareParse ++ [parseCall]) u
  obtain ⟨args,live,mem,ret,dest,poly⟩ :=
    send_parse (n := size) pc r.stack r.live r0 r1 r2
  obtain ⟨path,rights⟩ := parse_path idle.toIntact pc r.live
  obtain ⟨v,run,proj,same⟩ := move env tick path rights
  obtain ⟨site,stack,alive,regs⟩ := project proj
  have fixed : Anchor s raw := by
    unfold raw
    rw [run_append,prepare_parse_effect u]
    exact ⟨r.thread,r.vectors,r.fpsr,r.x18⟩
  have anchor := fixed.projected proj
  have eq (p : Address) (hit : (scope base s size).protected p) :
      v.mem.cells p = u.mem.cells p := (same p hit).symm.trans (congrArg (·.cells p) mem)
  have after := idle.transport eq
  have placed : ParseArgs base s v size :=
    ⟨site.trans args.pc,stack.trans args.stack,
      (regs _).trans args.input,(regs _).trans args.count,(regs _).trans args.poly⟩
  have lnk : v.readReg64 .lr = base + 80#64 := (regs _).trans ret
  have aligned : (v.readReg64 .lr).toNat % 4 = 0 := by
    rw [lnk]
    exact c.aligned 80 (by decide)
  exact ⟨v,run,after.enter fit placed.stack aligned (alive.trans live),placed,
    after.toIntact,Preserved.of_cells c eq,anchor,lnk,(regs _).trans dest,(regs _).trans poly⟩

#print axioms launch_parse

structure ToCoeff (c : Invocation base s size) (env : Environment base s size) (tick : Nat)
    (u : State) (v : State) : Prop where
  run : Step env tick u (coeffTrace base u.sp) v
  call : AtCall c v
  args : CoeffArgs base s v size
  intact : Intact c v
  kept : Preserved c u v
  anchor : Anchor s v
  link : v.readReg64 .lr = base + 100#64
  dest : v.readReg64 .x21 = (buffers s size).output.base
  poly : v.readReg64 .x22 = (buffers s size).poly.base
  roots : v.readReg64 .x23 = (buffers s size).inverseRoots.base

theorem launch_coeff (env : Environment base s size) (tick : Nat)

    (idle : Idle c u) (fit : required ≤ size) (r : Resume s s u) (pc : u.pc = base + 84#64)
    (r2 : u.readReg64 .x21 = (buffers s size).output.base)
    (r3 : u.readReg64 .x22 = (buffers s size).poly.base)
    : ∃ v, ToCoeff c env tick u v := by
  let raw := runDecoded (prepareCoeff ++ [coeffCall]) u
  obtain ⟨args,live,mem,ret,dest,poly,roots⟩ :=
    send_coeff (n := size) pc r.stack r.live r2 r3
  obtain ⟨path,rights⟩ := coeff_path idle.toIntact pc r.live
  obtain ⟨v,run,proj,same⟩ := move env tick path rights
  obtain ⟨site,stack,alive,regs⟩ := project proj
  have fixed : Anchor s raw := by
    unfold raw
    rw [run_append,prepare_coeff_effect u]
    exact ⟨r.thread,r.vectors,r.fpsr,r.x18⟩
  have anchor := fixed.projected proj
  have eq (p : Address) (hit : (scope base s size).protected p) :
      v.mem.cells p = u.mem.cells p := (same p hit).symm.trans (congrArg (·.cells p) mem)
  have after := idle.transport eq
  have placed : CoeffArgs base s v size :=
    ⟨site.trans args.pc,stack.trans args.stack,
      (regs _).trans args.poly,(regs _).trans args.inverseRoots⟩
  have lnk : v.readReg64 .lr = base + 100#64 := (regs _).trans ret
  have aligned : (v.readReg64 .lr).toNat % 4 = 0 := by
    rw [lnk]
    exact c.aligned 100 (by decide)
  exact ⟨v,run,after.enter fit placed.stack aligned (alive.trans live),placed,
    after.toIntact,Preserved.of_cells c eq,anchor,lnk,(regs _).trans dest,(regs _).trans poly,(regs _).trans roots⟩

#print axioms launch_coeff

structure ToExtend (c : Invocation base s size) (env : Environment base s size) (tick : Nat)
    (u : State) (v : State) : Prop where
  run : Step env tick u (extendTrace base u.sp) v
  call : AtCall c v
  args : ExtendArgs base s v size
  intact : Intact c v
  kept : Preserved c u v
  anchor : Anchor s v
  link : v.readReg64 .lr = base + 120#64

theorem launch_extend (env : Environment base s size) (tick : Nat)

    (idle : Idle c u) (fit : required ≤ size) (r : Resume s s u) (pc : u.pc = base + 100#64)
    (r2 : u.readReg64 .x21 = (buffers s size).output.base)
    (r3 : u.readReg64 .x22 = (buffers s size).poly.base)
    (r4 : u.readReg64 .x23 = (buffers s size).inverseRoots.base)
    : ∃ v, ToExtend c env tick u v := by
  let raw := runDecoded (prepareExtend ++ [extendCall]) u
  obtain ⟨args,live,mem,ret⟩ :=
    send_extend (n := size) pc r.stack r.live r2 r3 r4
  obtain ⟨path,rights⟩ := extend_path idle.toIntact pc r.live
  obtain ⟨v,run,proj,same⟩ := move env tick path rights
  obtain ⟨site,stack,alive,regs⟩ := project proj
  have fixed : Anchor s raw := by
    unfold raw
    rw [run_append,prepare_extend_effect u]
    exact ⟨r.thread,r.vectors,r.fpsr,r.x18⟩
  have anchor := fixed.projected proj
  have eq (p : Address) (hit : (scope base s size).protected p) :
      v.mem.cells p = u.mem.cells p := (same p hit).symm.trans (congrArg (·.cells p) mem)
  have after := idle.transport eq
  have placed : ExtendArgs base s v size :=
    ⟨site.trans args.pc,stack.trans args.stack,
      (regs _).trans args.poly,(regs _).trans args.values,(regs _).trans args.forwardRoots,(regs _).trans args.output⟩
  have lnk : v.readReg64 .lr = base + 120#64 := (regs _).trans ret
  have aligned : (v.readReg64 .lr).toNat % 4 = 0 := by
    rw [lnk]
    exact c.aligned 120 (by decide)
  exact ⟨v,run,after.enter fit placed.stack aligned (alive.trans live),placed,
    after.toIntact,Preserved.of_cells c eq,anchor,lnk⟩

#print axioms launch_extend

end Crypto.Kzg.ComputeCells.ARM64
