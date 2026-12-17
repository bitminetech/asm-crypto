import Proofs.KzgComputeCellsAndKzgProofs.X86Bridge
import Proofs.KzgComputeCellsAndKzgProofs.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.X86_64

variable {rom : Crypto.Baseline.Region → Prop}
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open X86
open Crypto.ChaCha20.X86_64 (execute)

variable {profile : Profile} {base : Val} {s u v : Cpu} {size : Nat}
    {c : Invocation rom profile base s size}

structure ToParse (c : Invocation rom profile base s size) (env : Environment c) (tick : Nat)
    (u : Cpu) (v : Cpu) : Prop where
  run : Step (c := c) env tick u (parseTrace base (u.regs.get .rsp)) v
  call : AtCall c v
  args : ParseArgs base s v size
  intact : Intact c v
  kept : Preserved c u v
  anchor : Anchor s v
  link : v.mem.readSize .q (v.regs.get .rsp) = base + 75#64
  setup : v.regs.get .rbx = (buffers s size).setup.base
  dest : v.regs.get .r13 = (buffers s size).output.base
  proofs : v.regs.get .r14 = (buffers s size).out.base
  poly : v.regs.get .r15 = (buffers s size).poly.base

theorem launch_parse (env : Environment c) (tick : Nat)

    (idle : Idle c u) (fit : required ≤ size) (r : Resume s s u) (pc : u.rip = base + 52#64)
    (r0 : u.regs.get .rbx = (buffers s size).setup.base)
    (r1 : u.regs.get .rbp = (buffers s size).input.base)
    (r2 : u.regs.get .r12 = (buffers s size).scratch.base)
    (r3 : u.regs.get .r13 = (buffers s size).output.base)
    (r4 : u.regs.get .r14 = (buffers s size).out.base)
    : ∃ v, ToParse c env tick u v := by
  let raw := execute (prepareParse ++ [parseCall]) u
  obtain ⟨args,live,mem,setup,dest,proofs,poly⟩ :=
    send_parse (n := size) pc r.stack r.live c.parse_target r0 r1 r2 r3 r4
  have path := parse_path idle.toIntact pc r.live r.stack live
  obtain ⟨m,run,kept⟩ := move c env tick path
  let v : Cpu := {raw with mem := m}
  obtain ⟨after,preserve,lnk⟩ := idle.through (v := raw) (out := v) kept (base + 75#64) mem
  have placed : ParseArgs base s v size := ⟨args.pc,args.stack,args.input,args.count,args.poly⟩
  have ret : v.mem.readSize .q (v.regs.get .rsp) = base + 75#64 := by rw [placed.stack]; exact lnk
  have target : canonical (v.mem.readSize .q (v.regs.get .rsp)) = true := by
    rw [ret]
    exact c.target 75 (by cases profile <;> decide +kernel)
  exact ⟨v,run,after.enter fit placed.stack target live,placed,after.toIntact,preserve,
    ⟨run.platform.trans r.platform⟩,ret,setup,dest,proofs,poly⟩

#print axioms launch_parse

structure ToCoeff (c : Invocation rom profile base s size) (env : Environment c) (tick : Nat)
    (u : Cpu) (v : Cpu) : Prop where
  run : Step (c := c) env tick u (coeffTrace base (u.regs.get .rsp)) v
  call : AtCall c v
  args : CoeffArgs base s v size
  intact : Intact c v
  kept : Preserved c u v
  anchor : Anchor s v
  link : v.mem.readSize .q (v.regs.get .rsp) = base + 94#64
  setup : v.regs.get .rbx = (buffers s size).setup.base
  dest : v.regs.get .r13 = (buffers s size).output.base
  proofs : v.regs.get .r14 = (buffers s size).out.base
  poly : v.regs.get .r15 = (buffers s size).poly.base

theorem launch_coeff (env : Environment c) (tick : Nat)

    (idle : Idle c u) (fit : required ≤ size) (r : Resume s s u) (pc : u.rip = base + 79#64)
    (r0 : u.regs.get .rbx = (buffers s size).setup.base)
    (r3 : u.regs.get .r13 = (buffers s size).output.base)
    (r4 : u.regs.get .r14 = (buffers s size).out.base)
    (r5 : u.regs.get .r15 = (buffers s size).poly.base)
    : ∃ v, ToCoeff c env tick u v := by
  let raw := execute (prepareCoeff ++ [coeffCall]) u
  obtain ⟨args,live,mem,setup,dest,proofs,poly⟩ :=
    send_coeff (n := size) pc r.stack r.live c.coeff_target r0 r3 r4 r5
  have path := coeff_path idle.toIntact pc r.live r.stack live
  obtain ⟨m,run,kept⟩ := move c env tick path
  let v : Cpu := {raw with mem := m}
  obtain ⟨after,preserve,lnk⟩ := idle.through (v := raw) (out := v) kept (base + 94#64) mem
  have placed : CoeffArgs base s v size := ⟨args.pc,args.stack,args.poly,args.inverseRoots⟩
  have ret : v.mem.readSize .q (v.regs.get .rsp) = base + 94#64 := by rw [placed.stack]; exact lnk
  have target : canonical (v.mem.readSize .q (v.regs.get .rsp)) = true := by
    rw [ret]
    exact c.target 94 (by cases profile <;> decide +kernel)
  exact ⟨v,run,after.enter fit placed.stack target live,placed,after.toIntact,preserve,
    ⟨run.platform.trans r.platform⟩,ret,setup,dest,proofs,poly⟩

#print axioms launch_coeff

structure ToFk20 (c : Invocation rom profile base s size) (env : Environment c) (tick : Nat)
    (u : Cpu) (v : Cpu) : Prop where
  run : Step (c := c) env tick u (fk20Trace base (u.regs.get .rsp)) v
  call : AtCall c v
  args : Fk20Args base s v size
  intact : Intact c v
  kept : Preserved c u v
  anchor : Anchor s v
  link : v.mem.readSize .q (v.regs.get .rsp) = base + 118#64

theorem launch_fk20 (fkTarget : canonical (fk20Base base) = true) (env : Environment c) (tick : Nat)

    (idle : Idle c u) (fit : required ≤ size) (r : Resume s s u) (pc : u.rip = base + 94#64)
    (r0 : u.regs.get .rbx = (buffers s size).setup.base)
    (r3 : u.regs.get .r13 = (buffers s size).output.base)
    (r4 : u.regs.get .r14 = (buffers s size).out.base)
    (r5 : u.regs.get .r15 = (buffers s size).poly.base)
    : ∃ v, ToFk20 c env tick u v := by
  let raw := execute (prepareFk20 ++ [fk20Call]) u
  obtain ⟨args,live,mem⟩ :=
    send_fk20 (n := size) pc r.stack r.live fkTarget r0 r3 r4 r5
  have path := fk20_path idle.toIntact pc r.live r.stack live
  obtain ⟨m,run,kept⟩ := move c env tick path
  let v : Cpu := {raw with mem := m}
  obtain ⟨after,preserve,lnk⟩ := idle.through (v := raw) (out := v) kept (base + 118#64) mem
  have placed : Fk20Args base s v size := ⟨args.pc,args.stack,args.setup,args.poly,args.arena,args.output,args.out⟩
  have ret : v.mem.readSize .q (v.regs.get .rsp) = base + 118#64 := by rw [placed.stack]; exact lnk
  have target : canonical (v.mem.readSize .q (v.regs.get .rsp)) = true := by
    rw [ret]
    exact c.target 118 (by cases profile <;> decide +kernel)
  exact ⟨v,run,after.enter fit placed.stack target live,placed,after.toIntact,preserve,
    ⟨run.platform.trans r.platform⟩,ret⟩

#print axioms launch_fk20

end Crypto.Kzg.ComputeCellsAndKzgProofs.X86_64
