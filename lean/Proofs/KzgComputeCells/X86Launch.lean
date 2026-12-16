import Proofs.KzgComputeCells.X86Bridge
import Proofs.KzgComputeCells.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCells.X86_64

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open X86
open Crypto.ChaCha20.X86_64 (execute)

variable {profile : Profile} {base : Val} {s u v : Cpu} {size : Nat}
    {c : Invocation profile base s size}

structure ToParse (c : Invocation profile base s size) (env : Environment c) (tick : Nat)
    (u : Cpu) (v : Cpu) : Prop where
  run : Step (c := c) env tick u (parseTrace base (u.regs.get .rsp)) v
  call : AtCall c v
  args : ParseArgs base s v size
  intact : Intact c v
  kept : Preserved c u v
  anchor : Anchor s v
  link : v.mem.readSize .q (v.regs.get .rsp) = base + 62#64
  dest : v.regs.get .r12 = (buffers s size).output.base
  poly : v.regs.get .r13 = (buffers s size).poly.base

theorem launch_parse (env : Environment c) (tick : Nat)

    (idle : Idle c u) (fit : required ≤ size) (r : Resume s s u) (pc : u.rip = base + 43#64)
    (r0 : u.regs.get .rdi = (buffers s size).input.base)
    (r1 : u.regs.get .rbp = (buffers s size).scratch.base)
    (r2 : u.regs.get .r12 = (buffers s size).output.base)
    : ∃ v, ToParse c env tick u v := by
  let raw := execute (prepareParse ++ [parseCall]) u
  obtain ⟨args,live,mem,dest,poly⟩ :=
    send_parse (n := size) pc r.stack r.live c.parse_target r0 r1 r2
  have path := parse_path idle.toIntact pc r.live r.stack live
  obtain ⟨m,run,kept⟩ := move c env tick path
  let v : Cpu := {raw with mem := m}
  obtain ⟨after,preserve,lnk⟩ := idle.through (v := raw) (out := v) kept (base + 62#64) mem
  have placed : ParseArgs base s v size := ⟨args.pc,args.stack,args.input,args.count,args.poly⟩
  have ret : v.mem.readSize .q (v.regs.get .rsp) = base + 62#64 := by rw [placed.stack]; exact lnk
  have target : canonical (v.mem.readSize .q (v.regs.get .rsp)) = true := by
    rw [ret]
    exact c.target 62 (by cases profile <;> decide +kernel)
  exact ⟨v,run,after.enter fit placed.stack target live,placed,after.toIntact,preserve,
    ⟨run.platform.trans r.platform⟩,ret,dest,poly⟩

#print axioms launch_parse

structure ToCoeff (c : Invocation profile base s size) (env : Environment c) (tick : Nat)
    (u : Cpu) (v : Cpu) : Prop where
  run : Step (c := c) env tick u (coeffTrace base (u.regs.get .rsp)) v
  call : AtCall c v
  args : CoeffArgs base s v size
  intact : Intact c v
  kept : Preserved c u v
  anchor : Anchor s v
  link : v.mem.readSize .q (v.regs.get .rsp) = base + 84#64
  dest : v.regs.get .r12 = (buffers s size).output.base
  poly : v.regs.get .r13 = (buffers s size).poly.base
  roots : v.regs.get .r14 = (buffers s size).inverseRoots.base

theorem launch_coeff (env : Environment c) (tick : Nat)

    (idle : Idle c u) (fit : required ≤ size) (r : Resume s s u) (pc : u.rip = base + 66#64)
    (r2 : u.regs.get .r12 = (buffers s size).output.base)
    (r3 : u.regs.get .r13 = (buffers s size).poly.base)
    : ∃ v, ToCoeff c env tick u v := by
  let raw := execute (prepareCoeff ++ [coeffCall]) u
  obtain ⟨args,live,mem,dest,poly,roots⟩ :=
    send_coeff (n := size) pc r.stack r.live c.coeff_target r2 r3
  have path := coeff_path idle.toIntact pc r.live r.stack live
  obtain ⟨m,run,kept⟩ := move c env tick path
  let v : Cpu := {raw with mem := m}
  obtain ⟨after,preserve,lnk⟩ := idle.through (v := raw) (out := v) kept (base + 84#64) mem
  have placed : CoeffArgs base s v size := ⟨args.pc,args.stack,args.poly,args.inverseRoots⟩
  have ret : v.mem.readSize .q (v.regs.get .rsp) = base + 84#64 := by rw [placed.stack]; exact lnk
  have target : canonical (v.mem.readSize .q (v.regs.get .rsp)) = true := by
    rw [ret]
    exact c.target 84 (by cases profile <;> decide +kernel)
  exact ⟨v,run,after.enter fit placed.stack target live,placed,after.toIntact,preserve,
    ⟨run.platform.trans r.platform⟩,ret,dest,poly,roots⟩

#print axioms launch_coeff

structure ToExtend (c : Invocation profile base s size) (env : Environment c) (tick : Nat)
    (u : Cpu) (v : Cpu) : Prop where
  run : Step (c := c) env tick u (extendTrace base (u.regs.get .rsp)) v
  call : AtCall c v
  args : ExtendArgs base s v size
  intact : Intact c v
  kept : Preserved c u v
  anchor : Anchor s v
  link : v.mem.readSize .q (v.regs.get .rsp) = base + 105#64

theorem launch_extend (env : Environment c) (tick : Nat)

    (idle : Idle c u) (fit : required ≤ size) (r : Resume s s u) (pc : u.rip = base + 84#64)
    (r2 : u.regs.get .r12 = (buffers s size).output.base)
    (r3 : u.regs.get .r13 = (buffers s size).poly.base)
    (r4 : u.regs.get .r14 = (buffers s size).inverseRoots.base)
    : ∃ v, ToExtend c env tick u v := by
  let raw := execute (prepareExtend ++ [extendCall]) u
  obtain ⟨args,live,mem⟩ :=
    send_extend (n := size) pc r.stack r.live c.extend_target r2 r3 r4
  have path := extend_path idle.toIntact pc r.live r.stack live
  obtain ⟨m,run,kept⟩ := move c env tick path
  let v : Cpu := {raw with mem := m}
  obtain ⟨after,preserve,lnk⟩ := idle.through (v := raw) (out := v) kept (base + 105#64) mem
  have placed : ExtendArgs base s v size := ⟨args.pc,args.stack,args.poly,args.values,args.forwardRoots,args.output⟩
  have ret : v.mem.readSize .q (v.regs.get .rsp) = base + 105#64 := by rw [placed.stack]; exact lnk
  have target : canonical (v.mem.readSize .q (v.regs.get .rsp)) = true := by
    rw [ret]
    exact c.target 105 (by cases profile <;> decide +kernel)
  exact ⟨v,run,after.enter fit placed.stack target live,placed,after.toIntact,preserve,
    ⟨run.platform.trans r.platform⟩,ret⟩

#print axioms launch_extend

end Crypto.Kzg.ComputeCells.X86_64
